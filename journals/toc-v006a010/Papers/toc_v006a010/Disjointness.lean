module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky Alexander A. Sherstov, "A
   Separation of NP and coNP in Multiparty Communication Complexity", toc-v006a010, DOI:
   https://doi.org/10.4086/toc.2010.v006a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v006a010.Defs
public import Papers.toc_v006a010.Discrepancy
public import Papers.toc_v006a010.DualAndPattern
public import Papers.toc_v006a010.NonExplicitSeparation
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pattern Tensors and Separation by Multiparty Disjointness (Section 6)

This module formalizes Section 6 of Gavinsky and Sherstov (2010) (`paper.md:505-560`):

* The `(k + 1, N, m, φ)`-pattern tensor (`PatternTensorInput`, `patternTensorFun`,
  `patternTensorDist`), with `M = N / m`, player `0` holding a `(k + 1)`-dimensional Boolean array
  of size `m * M ^ k`, and each player `1 ≤ j ≤ k` holding a vector `V_j : Fin m → Fin M`.
* **Theorem 6.1** (`theorem_6_1`): discrepancy bound
  `disc_P(H) ≤ 2 ^ (-d / 2 ^ k)` whenever `N ≥ 4 e m^2 k 2^(2^k) / d` (where `k` is the number of
  index players, i.e., `k_total - 1`).
* **Theorem 6.2** (`theorem_6_2`): `N(-F) = Ω(√m / 2 ^ k)` and
  `MA(-F) = Ω(m ^ (1 / 4) / 2 ^ (k / 2))` for the `(k + 1, N, m, OR_m)`-pattern tensor.
* **Multiparty Disjointness** (`multipartyDisj`): `N(DISJ) ≤ ⌈log₂ n⌉ + 2`, the subfunction
  embedding of the `OR_m`-pattern tensor into `DISJ`, and the class separation
  `coNP_k^{cc} ⊈ MA_k^{cc}`, `NP_k^{cc} ≠ coNP_k^{cc}`, `coNP_k^{cc} ⊈ BPP_k^{cc}` for
  `2 ≤ k(n) ≤ (1 / 2) log₂ log₂ n` witnessed by negated disjointness.

## Main definitions

* `Papers.«toc-v006a010».PatternTensorCoord`, `Papers.«toc-v006a010».PatternTensorInput`:
  coordinates and per-player input types for `(k + 1)`-party pattern tensors.
* `Papers.«toc-v006a010».patternTensorRestrict`, `Papers.«toc-v006a010».patternTensorFun`,
  `Papers.«toc-v006a010».patternTensorDist`: the projection `x|_{V_1, ..., V_k}`, pattern tensor
  function, and lifted distribution.
* `Papers.«toc-v006a010».multipartyDisj`: the `k`-party disjointness function
  `DISJ(x_1, ..., x_k) = ⋁_j ⋀_i x_{i, j}`.

## Main results

* `Papers.«toc-v006a010».theorem_6_1`: Theorem 6.1 (`paper.md:517-527`).
* `Papers.«toc-v006a010».theorem_6_2`: Theorem 6.2 (`paper.md:530-553`).
* `Papers.«toc-v006a010».nondetComplexity_multipartyDisj_le`: `N(DISJ) ≤ Nat.clog 2 n + 2`.
* `Papers.«toc-v006a010».disjointness_separation_loglog`: separation of `coNP_k^{cc}` from
  `MA_k^{cc}`, `NP_k^{cc}`, and `BPP_k^{cc}` by multiparty disjointness for
  `2 ≤ k(n) ≤ (1 / 2) log₂ log₂ n` (`paper.md:554-560`).
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### Pattern tensor inputs, functions, and lifted distributions -/

/-- Coordinates of the `(k + 1)`-dimensional Boolean array `x` in a `(k + 1, m * M, m, φ)`-pattern
tensor: a block index `r ∈ Fin m` and a `k`-tuple `a ∈ (Fin k → Fin M)`. -/
abbrev PatternTensorCoord (k m M : ℕ) : Type :=
  Fin m × (Fin k → Fin M)

/-- Input type for player `i : Fin (k + 1)` in a `(k + 1, m * M, m, φ)`-pattern tensor:
player `0` holds the array `x : PatternTensorCoord k m M → Bool`, and each player `j.succ` holds
a vector `V_j : Fin m → Fin M`. -/
@[ext]
structure PatternTensorInput (k m M : ℕ) (i : Fin (k + 1)) : Type where
  /-- Underlying value held by player `i`. -/
  val : Fin.cases (PatternTensorCoord k m M → Bool) (fun _ => Fin m → Fin M) i

instance instDecidableEqPatternTensorInput (k m M : ℕ) (i : Fin (k + 1)) :
    DecidableEq (PatternTensorInput k m M i) := by
  refine Fin.cases ?_ ?_ i
  · intro a b
    let fa : PatternTensorCoord k m M → Bool := a.val
    let fb : PatternTensorCoord k m M → Bool := b.val
    exact decidable_of_iff (∀ x ∈ (univ : Finset (PatternTensorCoord k m M)), fa x = fb x)
      ⟨fun h => PatternTensorInput.ext (funext fun x => h x (mem_univ x)),
        fun h x _ => congrFun (congrArg PatternTensorInput.val h) x⟩
  · intro j a b
    let fa : Fin m → Fin M := a.val
    let fb : Fin m → Fin M := b.val
    exact decidable_of_iff (∀ r ∈ (univ : Finset (Fin m)), fa r = fb r)
      ⟨fun h => PatternTensorInput.ext (funext fun r => h r (mem_univ r)),
        fun h r _ => congrFun (congrArg PatternTensorInput.val h) r⟩

instance instFintypePatternTensorInput (k m M : ℕ) (i : Fin (k + 1)) :
    Fintype (PatternTensorInput k m M i) := by
  refine Fin.cases ?_ ?_ i
  · exact Fintype.ofEquiv (PatternTensorCoord k m M → Bool)
      { toFun := fun x => ⟨x⟩
        invFun := fun x => x.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · intro j
    exact Fintype.ofEquiv (Fin m → Fin M)
      { toFun := fun x => ⟨x⟩
        invFun := fun x => x.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Equivalence splitting a pattern-tensor input profile into player `0`'s array `x` and the `k`
index vectors `V : Fin k → Fin m → Fin M`. -/
def patternTensorInputEquiv (k m M : ℕ) :
    (∀ i, PatternTensorInput k m M i) ≃
      (PatternTensorCoord k m M → Bool) × (Fin k → Fin m → Fin M) where
  toFun input := ((input 0).val, fun j => (input j.succ).val)
  invFun p := Fin.cases ⟨p.1⟩ (fun j => ⟨p.2 j⟩)
  left_inv input := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv p := by
    ext <;> rfl

/-- Cardinality of the `(k + 1)`-party pattern-tensor domain. -/
theorem card_patternTensorInput (k m M : ℕ) :
    Fintype.card (∀ i, PatternTensorInput k m M i) = 2 ^ (m * M ^ k) * M ^ (m * k) := by
  rw [Fintype.card_congr (patternTensorInputEquiv k m M), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul]

/-- The injective coordinate selection `r ↦ (r, V_1(r), ..., V_k(r))` induced by `V`. -/
def patternTensorEmb {k m M : ℕ} (V : Fin k → Fin m → Fin M) :
    Fin m ↪ PatternTensorCoord k m M where
  toFun r := (r, fun j => V j r)
  inj' _ _ h := congrArg Prod.fst h

/-- The projected `m`-bit string `x|_{V_1, ..., V_k}` (`paper.md:512`). -/
@[expose] def patternTensorRestrict {k m M : ℕ} (input : ∀ i, PatternTensorInput k m M i) :
    BitString m :=
  fun r => (input 0).val (r, fun j => (input j.succ).val r)

/-- The `(k + 1, m * M, m, φ)`-pattern tensor function `A(x, V_1, ..., V_k) = φ(x|_{V_1, ..., V_k})`
(`paper.md:509`). -/
@[expose] def patternTensorFun {k m M : ℕ} (φ : BitString m → Bool) :
    (∀ i, PatternTensorInput k m M i) → Bool :=
  fun input => φ (patternTensorRestrict input)

/-- The lifted probability distribution
`P(x, V_1, ..., V_k) = 2 ^ (-(m * M ^ k) + m) * M ^ (-(m * k)) * μ(x|_{V_1, ..., V_k})`
(`paper.md:523`). -/
noncomputable def patternTensorDist {k m M : ℕ} (hM : 0 < M) (μ : PMF (BitString m)) :
    PMF (∀ i, PatternTensorInput k m M i) := by
  classical
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ (m * k) := by positivity
  let w : (∀ i, PatternTensorInput k m M i) → ℝ := fun input =>
    (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
      (μ (patternTensorRestrict input)).toReal
  have hw_nonneg (input : ∀ i, PatternTensorInput k m M i) : 0 ≤ w input := by
    dsimp only [w]
    positivity
  have hsum_real : ∑ input : ∀ i, PatternTensorInput k m M i, w input = 1 := by
    rw [Fintype.sum_equiv (patternTensorInputEquiv k m M) w
      (fun p : (PatternTensorCoord k m M → Bool) × (Fin k → Fin m → Fin M) =>
        (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
          (μ (fun r => p.1 (patternTensorEmb p.2 r))).toReal)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    have hinner (V : Fin k → Fin m → Fin M) :
        ∑ x : PatternTensorCoord k m M → Bool,
            (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
              (μ (fun r => x (patternTensorEmb V r))).toReal =
          ((M : ℝ) ^ (m * k))⁻¹ := by
      rw [← Finset.mul_sum, sum_comp_emb (patternTensorEmb V) (fun z => (μ z).toReal),
        Cslib.Probability.PMF.sum_toReal μ, mul_one]
      have hcard_coord : Fintype.card (PatternTensorCoord k m M) = m * M ^ k := by
        simp [PatternTensorCoord]
      have hm_le : m ≤ m * M ^ k := Nat.le_mul_of_pos_right m (pow_pos hM k)
      rw [hcard_coord, Fintype.card_fin]
      have hpow : (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * (2 : ℝ) ^ (m * M ^ k - m) = 1 := by
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
        have : -(m * M ^ k : ℤ) + (m : ℤ) + ((m * M ^ k - m : ℕ) : ℤ) = 0 := by
          rw [Nat.cast_sub hm_le]; push_cast; ring
        rw [this, zpow_zero]
      calc (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
              (2 : ℝ) ^ (m * M ^ k - m)
          = ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * (2 : ℝ) ^ (m * M ^ k - m)) *
              ((M : ℝ) ^ (m * k))⁻¹ := by ring
        _ = ((M : ℝ) ^ (m * k))⁻¹ := by rw [hpow, one_mul]
    simp_rw [hinner]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
    push_cast
    exact mul_inv_cancel₀ hMpow_pos.ne'
  have hsum_enn : ∑ input : ∀ i, PatternTensorInput k m M i, ENNReal.ofReal (w input) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun input _ => hw_nonneg input), hsum_real,
      ENNReal.ofReal_one]
  exact PMF.ofFintype (fun input => ENNReal.ofReal (w input)) hsum_enn

/-- Pointwise probability mass of `patternTensorDist` as a real number. -/
theorem patternTensorDist_toReal {k m M : ℕ} (hM : 0 < M) (μ : PMF (BitString m))
    (input : ∀ i, PatternTensorInput k m M i) :
    (patternTensorDist (k := k) hM μ input).toReal =
      (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
        (μ (patternTensorRestrict input)).toReal := by
  unfold patternTensorDist
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Marginal joint probability under `patternTensorDist` equals the base probability under `μ`. -/
theorem jointProb_patternTensor {k m M : ℕ} (hM : 0 < M) (μ : PMF (BitString m))
    (f h : BitString m → Bool) (bf bh : Bool) :
    jointProb (patternTensorDist (k := k) hM μ)
        (patternTensorFun f) (patternTensorFun h) bf bh =
      ∑ z ∈ univ.filter (fun z : BitString m => f z = bf ∧ h z = bh), (μ z).toReal := by
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ (m * k) := by positivity
  rw [jointProb_eq_sum]
  conv_lhs => rw [sum_filter]
  simp only [patternTensorFun, patternTensorDist_toReal]
  trans ∑ input : ∀ i, PatternTensorInput k m M i,
      (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
        (if f (patternTensorRestrict input) = bf ∧ h (patternTensorRestrict input) = bh then
          (μ (patternTensorRestrict input)).toReal else 0)
  · exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [Fintype.sum_equiv (patternTensorInputEquiv k m M)
    (fun input : ∀ i, PatternTensorInput k m M i =>
      (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
        (if f (patternTensorRestrict input) = bf ∧ h (patternTensorRestrict input) = bh then
          (μ (patternTensorRestrict input)).toReal else 0))
    (fun p : (PatternTensorCoord k m M → Bool) × (Fin k → Fin m → Fin M) =>
      (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
        (if f (fun r => p.1 (patternTensorEmb p.2 r)) = bf ∧
            h (fun r => p.1 (patternTensorEmb p.2 r)) = bh then
          (μ (fun r => p.1 (patternTensorEmb p.2 r))).toReal else 0))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  have hinner (V : Fin k → Fin m → Fin M) :
      ∑ x : PatternTensorCoord k m M → Bool,
          (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
            (if f (fun r => x (patternTensorEmb V r)) = bf ∧
                h (fun r => x (patternTensorEmb V r)) = bh then
              (μ (fun r => x (patternTensorEmb V r))).toReal else 0) =
        ((M : ℝ) ^ (m * k))⁻¹ *
          ∑ z ∈ univ.filter (fun z : BitString m => f z = bf ∧ h z = bh), (μ z).toReal := by
    rw [← Finset.mul_sum,
      sum_comp_emb (patternTensorEmb V)
        (fun z => if f z = bf ∧ h z = bh then (μ z).toReal else 0)]
    have hcard_coord : Fintype.card (PatternTensorCoord k m M) = m * M ^ k := by
      simp [PatternTensorCoord]
    have hm_le : m ≤ m * M ^ k := Nat.le_mul_of_pos_right m (pow_pos hM k)
    rw [hcard_coord, Fintype.card_fin, ← sum_filter]
    have hpow : (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * (2 : ℝ) ^ (m * M ^ k - m) = 1 := by
      rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
      have : -(m * M ^ k : ℤ) + (m : ℤ) + ((m * M ^ k - m : ℕ) : ℤ) = 0 := by
        rw [Nat.cast_sub hm_le]; push_cast; ring
      rw [this, zpow_zero]
    calc (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹ *
            ((2 : ℝ) ^ (m * M ^ k - m) *
              ∑ z ∈ univ.filter (fun z : BitString m => f z = bf ∧ h z = bh), (μ z).toReal)
        = ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * (2 : ℝ) ^ (m * M ^ k - m)) *
            (((M : ℝ) ^ (m * k))⁻¹ *
              ∑ z ∈ univ.filter (fun z : BitString m => f z = bf ∧ h z = bh), (μ z).toReal) := by
            ring
      _ = ((M : ℝ) ^ (m * k))⁻¹ *
            ∑ z ∈ univ.filter (fun z : BitString m => f z = bf ∧ h z = bh), (μ z).toReal := by
            rw [hpow, one_mul]
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← pow_mul, ← mul_assoc]
  have hcancel : ((M ^ (m * k) : ℕ) : ℝ) * ((M : ℝ) ^ (m * k))⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ hMpow_pos.ne'
  rw [hcancel, one_mul]

/-! ### Coordinate collision tail bound and Theorem 6.1 -/

/-- For two independent uniform index tuples `V0, V1 : Fin k → Fin m → Fin M`, the probability
that every block `r ∈ I` has a player collision (`∃ j, V0 j r = V1 j r`) is at most
`((k : ℝ) / (M : ℝ)) ^ #I`. -/
private theorem prob_subset_badBlocks_le {k m M : ℕ} (hM : 0 < M) (I : Finset (Fin m)) :
    (#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
        ∀ r ∈ I, ∃ j : Fin k, p.1 j r = p.2 j r} : ℝ) /
      (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ) ≤
      ((k : ℝ) / (M : ℝ)) ^ #I := by
  classical
  -- Reindex `(V0, V1)` by block `r : Fin m`, obtaining `Fin m → (Fin k → Fin M) × (Fin k → Fin M)`.
  let B := (Fin k → Fin M) × (Fin k → Fin M)
  let e : ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) ≃ (Fin m → B) :=
    { toFun := fun p r => (fun j => p.1 j r, fun j => p.2 j r)
      invFun := fun q => (fun j r => (q r).1 j, fun j r => (q r).2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let isColl (b : B) : Prop := ∃ j : Fin k, b.1 j = b.2 j
  have hsingle : (#{b : B | isColl b} : ℝ) ≤ (k : ℝ) / (M : ℝ) * (Fintype.card B : ℝ) := by
    have hsub : (univ.filter fun b : B => isColl b) ⊆
        univ.biUnion fun j : Fin k => univ.filter fun b : B => b.1 j = b.2 j := by
      intro b hb
      obtain ⟨j, hj⟩ := (mem_filter.mp hb).2
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ b, hj⟩⟩
    have hcard_j (j : Fin k) :
        #{b : B | b.1 j = b.2 j} * M = Fintype.card B := by
      have : NeZero M := ⟨hM.ne'⟩
      let ej : {b : B // b.1 j = b.2 j} × Fin M ≃ B :=
        { toFun := fun q => (q.1.1.1, Function.update q.1.1.2 j (q.1.1.2 j + q.2))
          invFun := fun b => (⟨(b.1, Function.update b.2 j (b.1 j)), by simp⟩, b.2 j - b.1 j)
          left_inv := fun ⟨⟨⟨u, v⟩, huv⟩, d⟩ => by
            refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
            · funext i; by_cases hi : i = j
              · subst hi; simp only [Function.update_self]; exact huv
              · simp [hi]
            · dsimp only
              rw [Function.update_self, show u j = v j from huv, add_comm (v j),
                add_sub_cancel_right]
          right_inv := fun ⟨u, v⟩ => by
            refine Prod.ext rfl ?_
            funext i; by_cases hi : i = j
            · subst hi; simp only [Function.update_self, add_comm (u i), sub_add_cancel]
            · simp [hi] }
      have h := Fintype.card_congr ej
      simpa [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin] using h
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    calc (#{b : B | isColl b} : ℝ)
        ≤ ∑ j : Fin k, (#{b : B | b.1 j = b.2 j} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ = ∑ _j : Fin k, (Fintype.card B : ℝ) / (M : ℝ) := sum_congr rfl fun j _ => by
          rw [eq_div_iff hMpos.ne']
          exact_mod_cast hcard_j j
      _ = (k : ℝ) / (M : ℝ) * (Fintype.card B : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcard_eq :
      #{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
          ∀ r ∈ I, ∃ j : Fin k, p.1 j r = p.2 j r} =
        #{q : Fin m → B | ∀ r ∈ I, isColl (q r)} := by
    refine Finset.card_nbij e ?_ ?_ ?_
    · intro p hp
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
    · intro _ _ _ _ h; exact e.injective h
    · intro q hq
      exact ⟨e.symm q, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hq)).2⟩),
        e.apply_symm_apply q⟩
  have hprod_card :
      #{q : Fin m → B | ∀ r ∈ I, isColl (q r)} =
        (#{b : B | isColl b}) ^ #I * (Fintype.card B) ^ (m - #I) := by
    have hpi : (univ.filter fun q : Fin m → B => ∀ r ∈ I, isColl (q r)) =
        Fintype.piFinset fun r : Fin m => if r ∈ I then univ.filter isColl else univ := by
      ext q
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine ⟨fun h r => ?_, fun h r hr => ?_⟩
      · split_ifs with hr
        · exact mem_filter.mpr ⟨mem_univ _, h r hr⟩
        · exact mem_univ _
      · have hr' := h r
        simp only [hr, ↓reduceIte, mem_filter, mem_univ, true_and] at hr'
        exact hr'
    rw [hpi, Fintype.card_piFinset]
    simp_rw [apply_ite Finset.card]
    rw [prod_ite, prod_const, prod_const, card_univ, filter_mem_eq_inter, univ_inter]
    have hcompl : #(univ.filter fun r : Fin m => r ∉ I) = m - #I := by
      have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun r => r ∈ I)
      rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at hadd
      omega
    rw [hcompl]
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by
    have : 0 < Fintype.card B := by
      simp only [B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI_le : #I ≤ m := (card_le_univ I).trans_eq (Fintype.card_fin m)
  rw [hcard_eq, Fintype.card_congr e, hprod_card, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hsplit_den : (Fintype.card B : ℝ) ^ m =
      (Fintype.card B : ℝ) ^ #I * (Fintype.card B : ℝ) ^ (m - #I) := by
    rw [← pow_add, Nat.add_sub_of_le hI_le]
  rw [hsplit_den, mul_div_mul_right _ _ (pow_pos hB_pos _).ne', ← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ #I
  exact (div_le_iff₀ hB_pos).mpr hsingle

/-- **Theorem 6.1** (`paper.md:517-527`, with the exact factor `4 e m^2 k 2^(2^k) / d` matching
Theorem 6.2): let `h : {0, 1}^m → Bool` and `μ` be a probability distribution on `{0, 1}^m` whose
signed density `h ∘ μ` has zero Fourier coefficients below degree `d`. For `k ≥ 1` index players
(`k + 1` players total), `N = m * M` (`M ≥ 1`), if `N ≥ 4 e m^2 k 2^(2^k) / d`, then the lifted
`(k + 1, N, m)`-pattern tensor satisfies
`disc_P(H) ≤ 2 ^ (-d / 2 ^ k)`. -/
theorem theorem_6_1 {k m M d : ℕ} (hk : 1 ≤ k) (hM : 0 < M)
    (h : BitString m → Bool) (μ : PMF (BitString m))
    (hfour : ∀ S : Finset (Fin m), #S < d →
      fourierCoeff (fun z => signVal (h z) * (μ z).toReal) S = 0)
    (hN : 4 * Real.exp 1 * (m : ℝ) ^ 2 * (k : ℝ) * (2 : ℝ) ^ (2 ^ k) / (d : ℝ) ≤
      ((m * M : ℕ) : ℝ)) :
    NOF.discrepancy (patternTensorDist (k := k) hM μ) (patternTensorFun h) ≤
      (2 : ℝ) ^ (-(d : ℝ) / (2 : ℝ) ^ k) := by
  classical
  have (i : Fin (k + 1)) : Nonempty (PatternTensorInput k m M i) := by
    refine Fin.cases ?_ ?_ i
    · exact ⟨⟨fun _ => false⟩⟩
    · intro _; exact ⟨⟨fun _ => ⟨0, hM⟩⟩⟩
  -- Handle `d = 0` immediately since `disc ≤ 1 = 2^0`.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using NOF.discrepancy_le_one (ν := patternTensorDist (k := k) hM μ)
      (f := patternTensorFun h)
  let ψ : BitString m → ℝ := fun z => signVal (h z) * (μ z).toReal
  have hψ_norm : ∑ z : BitString m, |ψ z| = 1 := by
    simp only [ψ, abs_mul, abs_signVal, one_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact Cslib.Probability.PMF.sum_toReal μ
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    have h0 := hfour ∅ (by simp; omega)
    rw [fourierCoeff_eq_sum, Fintype.sum_unique, chi_empty, mul_one,
      Fintype.card_fin, pow_zero, div_one] at h0
    rw [Fintype.sum_unique] at hψ_norm
    dsimp only [ψ] at hψ_norm
    rw [h0, abs_zero] at hψ_norm
    norm_num at hψ_norm
  -- Step 1: Apply Theorem 3.1 (`last = 0`) to get `disc^(2^k) ≤ 2^(m * 2^k) * 𝔼_{V0, V1} |Γ(V0,
  -- V1)|`.
  set K : ℕ := 2 ^ k
  let combV (V0 V1 : Fin k → Fin m → Fin M) (z : BitString k) : Fin k → Fin m → Fin M :=
    fun j r => if z j then V1 j r else V0 j r
  let Γ (V0 V1 : Fin k → Fin m → Fin M) : ℝ :=
    𝔼 x : PatternTensorCoord k m M → Bool,
      ∏ z : BitString k, ψ (fun r => x (patternTensorEmb (combV V0 V1 z) r))
  have hdisc_pow :
      NOF.discrepancy (patternTensorDist (k := k) hM μ) (patternTensorFun h) ^ K ≤
        (2 : ℝ) ^ (m * K) *
          𝔼 V0 : Fin k → Fin m → Fin M, 𝔼 V1 : Fin k → Fin m → Fin M, |Γ V0 V1| := by
    have h31 := theorem_3_1 (0 : Fin (k + 1)) (patternTensorFun h)
      (patternTensorDist (k := k) hM μ)
    rw [Fintype.card_fin, Nat.add_sub_cancel] at h31
    have hcard_tot : (Fintype.card (∀ i, PatternTensorInput k m M i) : ℝ) =
        (2 : ℝ) ^ (m * M ^ k) * (M : ℝ) ^ (m * k) := by
      rw [card_patternTensorInput]; push_cast; rfl
    rw [hcard_tot, div_pow, div_le_iff₀ (by positivity)] at h31
    let ePow : BitString k ≃ ((univ : Finset (Fin (k + 1))).erase 0).powerset :=
      { toFun := fun z => ⟨(univ.filter fun j : Fin k => z j = true).map
            ⟨Fin.succ, Fin.succ_injective k⟩,
          mem_powerset.mpr fun a ha => by
            obtain ⟨j, _, rfl⟩ := mem_map.mp ha
            exact mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_univ _⟩⟩
        invFun := fun S j => decide (j.succ ∈ S.1)
        left_inv := fun z => by funext j; simp
        right_inv := fun S => by
          apply Subtype.ext
          ext a
          simp only [mem_map, mem_filter, mem_univ, true_and, decide_eq_true_eq,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro ha
            have ha0 : a ≠ 0 := (mem_erase.mp (mem_powerset.mp S.2 ha)).1
            refine ⟨a.pred ha0, ?_, Fin.succ_pred a ha0⟩
            simpa [Fin.succ_pred] using ha }
    have hfactor (a b : ∀ i, PatternTensorInput k m M i) :
        |𝔼 x : PatternTensorInput k m M 0,
            ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
              (signVal (patternTensorFun h (Function.update (S.piecewise b a) 0 x)) *
                (patternTensorDist (k := k) hM μ (Function.update (S.piecewise b a) 0 x)).toReal)| *
          ((2 : ℝ) ^ (m * M ^ k) * (M : ℝ) ^ (m * k)) ^ K =
        (2 : ℝ) ^ (m * K) * |Γ (fun j => (a j.succ).val) (fun j => (b j.succ).val)| := by
      have hprod (x : PatternTensorCoord k m M → Bool) :
          ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
              (signVal (patternTensorFun h (Function.update (S.piecewise b a) 0 ⟨x⟩)) *
                (patternTensorDist (k := k) hM μ
                  (Function.update (S.piecewise b a) 0 ⟨x⟩)).toReal) =
            ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹) ^ K *
              ∏ z : BitString k,
                ψ (fun r => x (patternTensorEmb
                  (combV (fun j => (a j.succ).val) (fun j => (b j.succ).val) z) r)) := by
        rw [← Finset.prod_coe_sort, ← Fintype.prod_equiv ePow
          (fun z : BitString k =>
            signVal (patternTensorFun h (Function.update ((ePow z).1.piecewise b a) 0 ⟨x⟩)) *
              (patternTensorDist (k := k) hM μ
                (Function.update ((ePow z).1.piecewise b a) 0 ⟨x⟩)).toReal)
          _ (fun _ => rfl)]
        have hterm (z : BitString k) :
            signVal (patternTensorFun h (Function.update ((ePow z).1.piecewise b a) 0 ⟨x⟩)) *
                (patternTensorDist (k := k) hM μ
                  (Function.update ((ePow z).1.piecewise b a) 0 ⟨x⟩)).toReal =
              ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹) *
                ψ (fun r => x (patternTensorEmb
                  (combV (fun j => (a j.succ).val) (fun j => (b j.succ).val) z) r)) := by
          have hrest :
              patternTensorRestrict (Function.update ((ePow z).1.piecewise b a) 0 ⟨x⟩) =
                fun r => x (patternTensorEmb
                  (combV (fun j => (a j.succ).val) (fun j => (b j.succ).val) z) r) := by
            funext r
            simp only [patternTensorRestrict, Function.update_self, patternTensorEmb]
            congr 2
            funext j
            rw [Function.update_of_ne (Fin.succ_ne_zero j)]
            by_cases hzj : z j = true
            · have hmem : j.succ ∈ (ePow z).1 := by simp [ePow, hzj]
              simp [Finset.piecewise_eq_of_mem _ _ _ hmem, combV, hzj]
            · have hnot : j.succ ∉ (ePow z).1 := by simp [ePow, hzj]
              simp [Finset.piecewise_eq_of_notMem _ _ _ hnot, combV, hzj]
          rw [patternTensorFun, patternTensorDist_toReal, hrest]
          dsimp only [ψ]
          ring
        simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, card_bitString]
        rw [← mul_pow]
      let e0 : PatternTensorInput k m M 0 ≃ (PatternTensorCoord k m M → Bool) :=
        { toFun := fun x => x.val
          invFun := fun x => ⟨x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.expect_equiv e0
        (fun x : PatternTensorInput k m M 0 =>
          ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
            (signVal (patternTensorFun h (Function.update (S.piecewise b a) 0 x)) *
              (patternTensorDist (k := k) hM μ
                (Function.update (S.piecewise b a) 0 x)).toReal))
        (fun x : PatternTensorCoord k m M → Bool =>
          ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
            (signVal (patternTensorFun h (Function.update (S.piecewise b a) 0 ⟨x⟩)) *
              (patternTensorDist (k := k) hM μ
                (Function.update (S.piecewise b a) 0 ⟨x⟩)).toReal)) (fun _ => rfl)]
      have hcoeff_nn :
          (0 : ℝ) ≤ ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹) ^ K := by
        positivity
      rw [show (𝔼 x : PatternTensorCoord k m M → Bool,
            ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
              (signVal (patternTensorFun h (Function.update (S.piecewise b a) 0 ⟨x⟩)) *
                (patternTensorDist (k := k) hM μ
                  (Function.update (S.piecewise b a) 0 ⟨x⟩)).toReal)) =
          𝔼 x : PatternTensorCoord k m M → Bool,
            ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹) ^ K *
              ∏ z : BitString k,
                ψ (fun r => x (patternTensorEmb
                  (combV (fun j => (a j.succ).val) (fun j => (b j.succ).val) z) r)) from
          Finset.expect_congr rfl fun x _ => hprod x]
      rw [← Finset.mul_expect, abs_mul, abs_of_nonneg hcoeff_nn]
      rw [mul_right_comm, ← mul_pow]
      have hMpow_ne : ((M : ℝ) ^ (m * k)) ≠ 0 := by positivity
      have hbase :
          ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹) *
            ((2 : ℝ) ^ (m * M ^ k) * (M : ℝ) ^ (m * k)) = (2 : ℝ) ^ m := by
        have h2 : (2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * (2 : ℝ) ^ (m * M ^ k) = (2 : ℝ) ^ m := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]; simp
        calc ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * ((M : ℝ) ^ (m * k))⁻¹) *
                ((2 : ℝ) ^ (m * M ^ k) * (M : ℝ) ^ (m * k))
            = ((2 : ℝ) ^ (-(m * M ^ k : ℤ) + (m : ℤ)) * (2 : ℝ) ^ (m * M ^ k)) *
                (((M : ℝ) ^ (m * k))⁻¹ * (M : ℝ) ^ (m * k)) := by ring
          _ = (2 : ℝ) ^ m * 1 := by rw [h2, inv_mul_cancel₀ hMpow_ne]
          _ = (2 : ℝ) ^ m := mul_one _
      rw [hbase, ← pow_mul]
    have heq :
        (𝔼 a : ∀ i, PatternTensorInput k m M i, 𝔼 b : ∀ i, PatternTensorInput k m M i,
          |𝔼 x : PatternTensorInput k m M 0,
            ∏ S ∈ (univ.erase (0 : Fin (k + 1))).powerset,
              (signVal (patternTensorFun h (Function.update (S.piecewise b a) 0 x)) *
                (patternTensorDist (k :=
                  k) hM μ (Function.update (S.piecewise b a) 0 x)).toReal)|) *
          ((2 : ℝ) ^ (m * M ^ k) * (M : ℝ) ^ (m * k)) ^ K =
        (2 : ℝ) ^ (m * K) *
          𝔼 V0 : Fin k → Fin m → Fin M, 𝔼 V1 : Fin k → Fin m → Fin M, |Γ V0 V1| := by
      rw [Finset.expect_mul]
      simp_rw [Finset.expect_mul, hfactor, ← Finset.mul_expect]
      congr 1
      rw [Fintype.expect_equiv (patternTensorInputEquiv k m M)
        (fun a : ∀ i, PatternTensorInput k m M i =>
          𝔼 b : ∀ i, PatternTensorInput k m M i,
            |Γ (fun j => (a j.succ).val) (fun j => (b j.succ).val)|)
        (fun p : (PatternTensorCoord k m M → Bool) × (Fin k → Fin m → Fin M) =>
          𝔼 b : ∀ i, PatternTensorInput k m M i, |Γ p.2 (fun j => (b j.succ).val)|) (fun _ => rfl)]
      rw [Fintype.expect_prod_type]
      dsimp only
      rw [Finset.expect_const univ_nonempty]
      refine Finset.expect_congr rfl fun V0 _ => ?_
      rw [Fintype.expect_equiv (patternTensorInputEquiv k m M)
        (fun b : ∀ i, PatternTensorInput k m M i => |Γ V0 (fun j => (b j.succ).val)|)
        (fun q : (PatternTensorCoord k m M → Bool) × (Fin k → Fin m → Fin M) => |Γ V0 q.2|)
        (fun _ => rfl)]
      rw [Fintype.expect_prod_type]
      dsimp only
      rw [Finset.expect_const univ_nonempty]
    exact h31.trans_eq heq
  -- Step 2: Pointwise bound in terms of the number of colliding blocks `B(V0, V1)`.
  let badBlocks (V0 V1 : Fin k → Fin m → Fin M) : Finset (Fin m) :=
    univ.filter fun r => ∃ j : Fin k, V0 j r = V1 j r
  have hpt (V0 V1 : Fin k → Fin m → Fin M) :
      (2 : ℝ) ^ (m * K) * |Γ V0 V1| ≤
        if d ≤ #(badBlocks V0 V1) then (2 : ℝ) ^ (#(badBlocks V0 V1) * K) else 0 := by
    let ι : BitString k → Fin m ↪ PatternTensorCoord k m M := fun z =>
      patternTensorEmb (combV V0 V1 z)
    split_ifs with hbd
    · -- Union contains all `K` distinct points in every non-bad block `r ∉ badBlocks V0 V1`.
      have hcard_union : (m - #(badBlocks V0 V1)) * K ≤
          #(univ.biUnion fun z : BitString k => univ.image (ι z)) := by
        let goodPairs : Finset ((Fin m) × BitString k) :=
          (univ.filter fun r : Fin m => r ∉ badBlocks V0 V1) ×ˢ univ
        have hsub : goodPairs.image (fun q => ι q.2 q.1) ⊆
            univ.biUnion fun z : BitString k => univ.image (ι z) := by
          intro c hc
          obtain ⟨⟨r, z⟩, _, rfl⟩ := mem_image.mp hc
          exact mem_biUnion.mpr ⟨z, mem_univ z, mem_image_of_mem _ (mem_univ r)⟩
        have hinj : Set.InjOn (fun q : Fin m × BitString k => ι q.2 q.1) goodPairs := by
          intro ⟨r₁, z₁⟩ hq₁ ⟨r₂, z₂⟩ _ heq
          have hr : r₁ = r₂ := congrArg Prod.fst heq
          subst hr
          have ha : (fun j => combV V0 V1 z₁ j r₁) = fun j => combV V0 V1 z₂ j r₁ :=
            congrArg Prod.snd heq
          have hgood : ∀ j : Fin k, V0 j r₁ ≠ V1 j r₁ := by
            have hnot := (mem_filter.mp (mem_product.mp hq₁).1).2
            simp only [badBlocks, mem_filter, mem_univ, true_and, not_exists] at hnot
            exact hnot
          have hz : z₁ = z₂ := by
            funext j
            have hj := congrFun ha j
            simp only [combV] at hj
            cases hz₁ : z₁ j <;> cases hz₂ : z₂ j <;> simp_all [hgood j, (hgood j).symm]
          exact Prod.ext rfl hz
        have hgood_card : #goodPairs = (m - #(badBlocks V0 V1)) * K := by
          rw [card_product, card_univ, card_bitString]
          congr 1
          have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
            (fun r => r ∈ badBlocks V0 V1)
          rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at hadd
          omega
        rw [← hgood_card, ← card_image_of_injOn hinj]
        exact card_le_card hsub
      have hL1 := abs_expect_prod_comp_le_two_pow_neg_card_union (fun z r => ι z r) hψ_norm
      have hb_le_m : #(badBlocks V0 V1) ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
      calc (2 : ℝ) ^ (m * K) * |Γ V0 V1|
          ≤ (2 : ℝ) ^ (m * K) *
              (2 : ℝ) ^ (-(#(univ.biUnion fun z => univ.image (fun r => ι z r)) : ℤ)) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ ≤ (2 : ℝ) ^ (m * K) * (2 : ℝ) ^ (-((m - #(badBlocks V0 V1)) * K : ℤ)) :=
            mul_le_mul_of_nonneg_left
              (zpow_le_zpow_right₀ one_le_two (Int.neg_le_neg (by exact_mod_cast hcard_union)))
              (by positivity)
        _ = (2 : ℝ) ^ (#(badBlocks V0 V1) * K) := by
            rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ)]
            congr 1
            have hsum_nat : (m - #(badBlocks V0 V1)) * K + #(badBlocks V0 V1) * K = m * K := by
              rw [← add_mul, Nat.sub_add_cancel hb_le_m]
            have hsum_int : ((m - #(badBlocks V0 V1)) * K : ℤ) + (#(badBlocks V0 V1) * K : ℤ) =
                (m * K : ℤ) := by exact_mod_cast hsum_nat
            push_cast at hsum_int ⊢
            linarith
    · push Not at hbd
      -- For `z = 0`, every shared coordinate lies in a bad block, so `#shared ≤ #(badBlocks) < d`.
      have hshared : #((univ.map (ι 0)) ∩
          ((univ.erase 0).biUnion fun z => univ.map (ι z))) < d := by
        have hsub : (univ.map (ι 0)) ∩ ((univ.erase 0).biUnion fun z => univ.map (ι z)) ⊆
            (badBlocks V0 V1).map (ι 0) := by
          intro c hc
          obtain ⟨hc0, hco⟩ := mem_inter.mp hc
          obtain ⟨r, -, rfl⟩ := mem_map.mp hc0
          obtain ⟨z, hz_ne, hcz⟩ := mem_biUnion.mp hco
          obtain ⟨r', -, hr'⟩ := mem_map.mp hcz
          have hreq : r' = r := congrArg Prod.fst hr'
          subst r'
          have hz0 : z ≠ 0 := (mem_erase.mp hz_ne).1
          obtain ⟨j, hj⟩ : ∃ j : Fin k, z j = true := by
            by_contra hall
            push Not at hall
            apply hz0
            funext j
            exact Bool.eq_false_iff.mpr (hall j)
          have hι (z : BitString k) (r : Fin m) : ι z r = (r, fun j => combV V0 V1 z j r) := rfl
          have hval : V1 j r = V0 j r := by
            have := congrFun (congrArg Prod.snd hr') j
            rw [hι, hι] at this
            simpa [combV, hj, Bool.zero_eq_false] using this
          exact mem_map.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, ⟨j, hval.symm⟩⟩, rfl⟩
        calc _ ≤ #((badBlocks V0 V1).map (ι 0)) := card_le_card hsub
          _ = #(badBlocks V0 V1) := card_map _
          _ < d := hbd
      have h0 := expect_prod_comp_eq_zero_of_unique_coords ι hfour 0 hshared
      have hΓ0 : Γ V0 V1 = 0 := by dsimp only [Γ]; convert h0
      rw [hΓ0, abs_zero, mul_zero]
  -- Step 3: Sum over `b ∈ Icc d m` using `prob_subset_badBlocks_le` and
  -- `choose_le_exp_mul_div_pow`.
  have hexp_le :
      (2 : ℝ) ^ (m * K) *
          𝔼 V0 : Fin k → Fin m → Fin M, 𝔼 V1 : Fin k → Fin m → Fin M, |Γ V0 V1| ≤
        (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [← Fintype.expect_prod_type
      (f := fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) => |Γ p.1 p.2|)]
    have h1 : (2 : ℝ) ^ (m * K) *
          𝔼 p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M), |Γ p.1 p.2| ≤
        𝔼 p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M),
          (if d ≤ #(badBlocks p.1 p.2) then (2 : ℝ) ^ (#(badBlocks p.1 p.2) * K) else 0) := by
      rw [Finset.mul_expect]
      exact Finset.expect_le_expect fun p _ => hpt p.1 p.2
    have h2 :
        𝔼 p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M),
            (if d ≤ #(badBlocks p.1 p.2) then (2 : ℝ) ^ (#(badBlocks p.1 p.2) * K) else 0) =
          ∑ b ∈ Icc d m,
            (2 : ℝ) ^ (b * K) *
              ((#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                  #(badBlocks p.1 p.2) = b} : ℝ) /
                (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ)) := by
      rw [Fintype.expect_eq_sum_div_card,
        ← Finset.sum_fiberwise_of_maps_to
          (g := fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) => #(badBlocks p.1 p.2))
          (t := range (m + 1))
          (fun p _ => mem_range.mpr
            (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m)))),
        sum_div]
      have hfilt :
          ∑ b ∈ range (m + 1),
              (∑ p ∈ univ.filter (fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) =>
                #(badBlocks p.1 p.2) = b),
                if d ≤ #(badBlocks p.1 p.2) then (2 : ℝ) ^ (#(badBlocks p.1 p.2) * K) else 0) /
                (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ) =
            ∑ b ∈ (range (m + 1)).filter (fun b => d ≤ b),
              (2 : ℝ) ^ (b * K) *
                ((#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                    #(badBlocks p.1 p.2) = b} : ℝ) /
                  (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun b _ => ?_
        by_cases hdb : d ≤ b
        · simp only [hdb, ↓reduceIte]
          have hsum_c :
              (∑ p ∈ univ.filter (fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) =>
                #(badBlocks p.1 p.2) = b),
                if d ≤ #(badBlocks p.1 p.2) then (2 : ℝ) ^ (#(badBlocks p.1 p.2) * K) else 0) =
              ∑ _p ∈ univ.filter (fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) =>
                #(badBlocks p.1 p.2) = b), (2 : ℝ) ^ (b * K) :=
            sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]; simp [hdb]
          rw [hsum_c, sum_const, nsmul_eq_mul]
          ring
        · simp only [hdb, ↓reduceIte]
          have h0 : ∑ p ∈ univ.filter (fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) =>
              #(badBlocks p.1 p.2) = b),
              (if d ≤ #(badBlocks p.1 p.2) then (2 : ℝ) ^ (#(badBlocks p.1 p.2) * K) else 0) = 0 :=
            sum_eq_zero fun p hp => by rw [(mem_filter.mp hp).2]; simp [hdb]
          rw [h0, zero_div]
      have hIcc : (range (m + 1)).filter (fun b => d ≤ b) = Icc d m := by
        ext b; simp only [mem_filter, mem_range, mem_Icc]; omega
      rw [hfilt, hIcc]
    have hprob_b (b : ℕ) :
        (#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
            #(badBlocks p.1 p.2) = b} : ℝ) /
          (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ) ≤
        (m.choose b : ℝ) * ((k : ℝ) / (M : ℝ)) ^ b := by
      have hsub : (univ.filter fun p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) =>
            #(badBlocks p.1 p.2) = b) ⊆
          ((univ : Finset (Fin m)).powersetCard b).biUnion fun I =>
            univ.filter fun p => ∀ r ∈ I, ∃ j : Fin k, p.1 j r = p.2 j r := by
        intro p hp
        have hb := (mem_filter.mp hp).2
        refine mem_biUnion.mpr ⟨badBlocks p.1 p.2, mem_powersetCard.mpr ⟨subset_univ _, hb⟩,
          mem_filter.mpr ⟨mem_univ p, fun r hr => (mem_filter.mp hr).2⟩⟩
      have htot_pos :
          (0 : ℝ) < (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff (α := (Fin k → Fin m → Fin M) ×
          (Fin k → Fin m → Fin M)).mpr ⟨(fun _ _ => ⟨0, hM⟩, fun _ _ => ⟨0, hM⟩)⟩
      calc (#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
              #(badBlocks p.1 p.2) = b} : ℝ) /
            (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ)
          ≤ (∑ I ∈ (univ : Finset (Fin m)).powersetCard b,
              (#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                  ∀ r ∈ I, ∃ j : Fin k, p.1 j r = p.2 j r} : ℝ)) /
            (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ) := by
            gcongr
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        _ = ∑ I ∈ (univ : Finset (Fin m)).powersetCard b,
              (#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                  ∀ r ∈ I, ∃ j : Fin k, p.1 j r = p.2 j r} : ℝ) /
              (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ) :=
            sum_div _ _ _
        _ ≤ ∑ I ∈ (univ : Finset (Fin m)).powersetCard b, ((k : ℝ) / (M : ℝ)) ^ b := by
            refine sum_le_sum fun I hI => ?_
            have hIc := (mem_powersetCard.mp hI).2
            simpa [hIc] using prob_subset_badBlocks_le (k := k) (m := m) hM I
        _ = (m.choose b : ℝ) * ((k : ℝ) / (M : ℝ)) ^ b := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm_le (b : ℕ) (hb : b ∈ Icc d m) :
        (2 : ℝ) ^ (b * K) *
            ((#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                #(badBlocks p.1 p.2) = b} : ℝ) /
              (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ)) ≤
          (1 / 4 : ℝ) ^ b := by
      obtain ⟨hdb, _⟩ := mem_Icc.mp hb
      have hb1 : 1 ≤ b := by omega
      have hcho := choose_le_exp_mul_div_pow m hb1
      have hratio : (2 : ℝ) ^ K * (Real.exp 1 * (m : ℝ) / (b : ℝ)) * ((k : ℝ) / (M : ℝ)) ≤
        1 / 4 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hdb' : (d : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdb
        have hN' : 4 * Real.exp 1 * (m : ℝ) ^ 2 * (k : ℝ) * (2 : ℝ) ^ K ≤
            (m : ℝ) * (M : ℝ) * (d : ℝ) := by
          have := (div_le_iff₀ hd_pos).mp hN
          simpa [K, Nat.cast_mul] using this
        have hN_cancel : 4 * Real.exp 1 * (m : ℝ) * (k : ℝ) * (2 : ℝ) ^ K ≤ (M : ℝ) * (d : ℝ) := by
          nlinarith
        have hMb : (M : ℝ) * (d : ℝ) ≤ (M : ℝ) * (b : ℝ) := by nlinarith
        rw [show (2 : ℝ) ^ K * (Real.exp 1 * (m : ℝ) / (b : ℝ)) * ((k : ℝ) / (M : ℝ)) =
            (Real.exp 1 * (m : ℝ) * (k : ℝ) * (2 : ℝ) ^ K) / ((M : ℝ) * (b : ℝ)) by ring,
          div_le_iff₀ (by positivity)]
        linarith
      calc (2 : ℝ) ^ (b * K) *
            ((#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                #(badBlocks p.1 p.2) = b} : ℝ) /
              (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ))
          ≤ (2 : ℝ) ^ (b * K) * ((m.choose b : ℝ) * ((k : ℝ) / (M : ℝ)) ^ b) :=
            mul_le_mul_of_nonneg_left (hprob_b b) (by positivity)
        _ ≤ (2 : ℝ) ^ (b * K) * ((Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b * ((k : ℝ) / (M : ℝ)) ^ b)
          := by
            gcongr
        _ = ((2 : ℝ) ^ K * (Real.exp 1 * (m : ℝ) / (b : ℝ)) * ((k : ℝ) / (M : ℝ))) ^ b := by
            rw [mul_comm b K, pow_mul, mul_pow, mul_pow]; ring
        _ ≤ (1 / 4 : ℝ) ^ b := pow_le_pow_left₀ (by positivity) hratio b
    have hgeom : ∑ b ∈ Icc d m, (1 / 4 : ℝ) ^ b ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
      by_cases hdm : d ≤ m
      · have hshift : ∑ b ∈ Icc d m, (1 / 4 : ℝ) ^ b =
            (1 / 4 : ℝ) ^ d * ∑ j ∈ range (m - d + 1), (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun b => b - d) (fun j => j + d) ?_ ?_ ?_ ?_ ?_
          · intro b hb; simp only [mem_Icc, mem_range] at hb ⊢; omega
          · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
          · intro b hb; simp only [mem_Icc] at hb; omega
          · intro _ _; omega
          · intro b hb; simp only [mem_Icc] at hb
            rw [← pow_add, add_tsub_cancel_of_le hb.1]
        rw [hshift]
        have hgeo : ∑ j ∈ range (m - d + 1), (1 / 4 : ℝ) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have h0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (m - d + 1) := by positivity
          have hrew : ((1 / 4 : ℝ) ^ (m - d + 1) - 1) / (1 / 4 - 1) =
              (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m - d + 1)) := by ring
          linarith
        have hpow_le : (1 / 4 : ℝ) ^ d * 2 ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
          have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
          rw [h4, ← zpow_natCast ((2 : ℝ) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add_one₀ two_ne_zero]
          refine zpow_le_zpow_right₀ one_le_two ?_
          omega
        exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans hpow_le
      · rw [Icc_eq_empty hdm, sum_empty]; positivity
    calc (2 : ℝ) ^ (m * K) *
          𝔼 p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M), |Γ p.1 p.2|
        ≤ ∑ b ∈ Icc d m,
            (2 : ℝ) ^ (b * K) *
              ((#{p : (Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M) |
                  #(badBlocks p.1 p.2) = b} : ℝ) /
                (Fintype.card ((Fin k → Fin m → Fin M) × (Fin k → Fin m → Fin M)) : ℝ)) :=
          h1.trans_eq h2
      _ ≤ ∑ b ∈ Icc d m, (1 / 4 : ℝ) ^ b := sum_le_sum hterm_le
      _ ≤ (2 : ℝ) ^ (-(d : ℤ)) := hgeom
  -- Step 4: Take the `K = 2^k`-th root.
  have hK_pos : 0 < K := Nat.two_pow_pos k
  have hD_pow : NOF.discrepancy (patternTensorDist (k := k) hM μ) (patternTensorFun h) ^ K ≤
      ((2 : ℝ) ^ (-(d : ℝ) / (2 : ℝ) ^ k)) ^ K := by
    have hrhs : ((2 : ℝ) ^ (-(d : ℝ) / (2 : ℝ) ^ k)) ^ K = (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [← Real.rpow_natCast _ K, ← Real.rpow_mul zero_le_two]
      have hK_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      have hexp : -(d : ℝ) / (2 : ℝ) ^ k * (K : ℝ) = -(d : ℝ) := by
        simp only [K, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      rw [hexp, ← Real.rpow_intCast 2 (-(d : ℤ))]
      push_cast; rfl
    rw [hrhs]
    exact hdisc_pow.trans hexp_le
  have hR0 : 0 ≤ (2 : ℝ) ^ (-(d : ℝ) / (2 : ℝ) ^ k) := by positivity
  by_contra hgt
  push Not at hgt
  have := pow_lt_pow_left₀ hgt hR0 hK_pos.ne'
  linarith

/-! ### Theorem 6.2: Nondeterministic and Merlin–Arthur bounds for `(k + 1, N, m, OR_m)` -/

/-- **Theorem 6.2** (`paper.md:530-553`): let `k ≥ 1` (`k + 1` players), `m ≥ 1`, `M ≥ 1` with
`N = m * M` and `d = deg_{1/3}(OR_m)` satisfying `N ≥ 4 e m^2 k 2^(2^k) / d` and
`√m / 2 ^ k ≥ 18`. Then for the `(k + 1, N, m, OR_m)`-pattern tensor `F`:
1. `N(-F) ≥ (1 / 6) * √m / 2 ^ k`;
2. `MA(-F) ≥ (1 / 320) * m ^ (1 / 4) / 2 ^ (k / 2)`. -/
theorem theorem_6_2 {k m M : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hM : 0 < M)
    (hN : 4 * Real.exp 1 * (m : ℝ) ^ 2 * (k : ℝ) * (2 : ℝ) ^ (2 ^ k) /
        (approxDegreeSign (1 / 3) (fun z => signVal (orFun m z)) : ℝ) ≤ ((m * M : ℕ) : ℝ))
    (hscale : 18 ≤ Real.sqrt (m : ℝ) / (2 : ℝ) ^ k) :
    (∀ c : ℕ, coNondetComplexity (patternTensorFun (k := k) (M := M) (orFun m)) ≤ c →
        (1 / 6 : ℝ) * Real.sqrt (m : ℝ) / (2 : ℝ) ^ k ≤ (c : ℝ)) ∧
    (∀ c : ℕ, maComplexityStd (fun u => !patternTensorFun (k := k) (M := M) (orFun m) u) ≤ c →
        (1 / 320 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (c : ℝ)) := by
  classical
  have (i : Fin (k + 1)) : Nonempty (PatternTensorInput k m M i) := by
    refine Fin.cases ?_ ?_ i
    · exact ⟨⟨fun _ => false⟩⟩
    · intro _; exact ⟨⟨fun _ => ⟨0, hM⟩⟩⟩
  set d := approxDegreeSign (1 / 3) (fun z => signVal (orFun m z))
  obtain ⟨ψ, hψ_norm, hψ_four, _, hψ0⟩ := theorem_5_1 (m := m) hm
  obtain ⟨h, μ, hdecomp, hμ_eq, hsign0⟩ := exists_sign_pmf_of_sum_abs_eq_one hψ_norm
  have hfour' : ∀ S : Finset (Fin m), #S < d →
      fourierCoeff (fun z => signVal (h z) * (μ z).toReal) S = 0 := by
    intro S hS
    have heq : (fun z => signVal (h z) * (μ z).toReal) = ψ := funext fun z => (hdecomp z).symm
    rw [heq]; exact hψ_four S hS
  set F := patternTensorFun (k := k) (M := M) (orFun m)
  set H := patternTensorFun (k := k) (M := M) h
  set P := patternTensorDist (k := k) hM μ
  have hdisc : NOF.discrepancy P H ≤ (2 : ℝ) ^ (-(d : ℝ) / (2 : ℝ) ^ k) :=
    theorem_6_1 hk hM h μ hfour' hN
  have hh0 : h 0 = false := hsign0 0 (by linarith)
  have hα_eq : jointProb P F H false false = ψ 0 := by
    rw [jointProb_patternTensor]
    have hfilt : (univ.filter fun z : BitString m => orFun m z = false ∧ h z = false) = {0} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton, orFun_eq_false_iff]
      exact ⟨And.left, fun hz => ⟨hz, hz ▸ hh0⟩⟩
    rw [hfilt, sum_singleton, hμ_eq, abs_of_pos (by linarith)]
  have hβ_eq : jointProb P F H false true = 0 := by
    rw [jointProb_patternTensor]
    have hfilt : (univ.filter fun z : BitString m => orFun m z = false ∧ h z = true) = ∅ := by
      ext z
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, orFun_eq_false_iff]
      rintro ⟨rfl, ht⟩
      simp [hh0] at ht
    rw [hfilt, sum_empty]
  have hD_pos : 0 < NOF.discrepancy P H := by
    let u0 : ∀ i, PatternTensorInput k m M i :=
      Fin.cases ⟨fun _ => false⟩ (fun _ => ⟨fun _ => ⟨0, hM⟩⟩)
    let φ : ∀ i : Fin (k + 1), NOF.View (PatternTensorInput k m M) i → Bool :=
      fun i v => decide (∀ j : {j : Fin (k + 1) // j ≠ i}, v j = u0 j.1)
    have hcyl : (univ.filter fun u : ∀ i, PatternTensorInput k m M i =>
        u ∈ NOF.cylinderIntersection φ) = {u0} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, NOF.mem_cylinderIntersection, mem_singleton,
        φ, decide_eq_true_eq]
      constructor
      · intro hu
        funext i
        have hex_ne : ∃ j : Fin (k + 1), j ≠ i := by
          by_cases hi : i = 0
          · exact ⟨⟨1, by omega⟩, by subst hi; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
          · exact ⟨0, Ne.symm hi⟩
        obtain ⟨j, hji⟩ := hex_ne
        exact hu j ⟨i, hji.symm⟩
      · rintro rfl _ _; rfl
    have hle := NOF.abs_sum_le_discrepancy P H φ
    rw [hcyl, sum_singleton, abs_mul, abs_signVal, mul_one,
      abs_of_nonneg ENNReal.toReal_nonneg] at hle
    have hP0_pos : 0 < (P u0).toReal := by
      rw [patternTensorDist_toReal]
      have hrest : patternTensorRestrict u0 = 0 := by funext r; rfl
      rw [hrest, hμ_eq, abs_of_pos (by linarith)]
      positivity
    linarith
  set Q := Real.logb 2
    (jointProb P F H false false / (jointProb P F H false true + NOF.discrepancy P H))
  have hQ_ge : (d : ℝ) / (2 : ℝ) ^ k - 3 ≤ Q := by
    have hratio : (2 : ℝ) ^ ((d : ℝ) / (2 : ℝ) ^ k - 3) ≤
        jointProb P F H false false / (jointProb P F H false true + NOF.discrepancy P H) := by
      rw [hα_eq, hβ_eq, zero_add, le_div_iff₀ hD_pos]
      calc (2 : ℝ) ^ ((d : ℝ) / (2 : ℝ) ^ k - 3) * NOF.discrepancy P H
          ≤ (2 : ℝ) ^ ((d : ℝ) / (2 : ℝ) ^ k - 3) * (2 : ℝ) ^ (-(d : ℝ) / (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hdisc (by positivity)
        _ = (2 : ℝ) ^ (((d : ℝ) / (2 : ℝ) ^ k - 3) + (-(d : ℝ) / (2 : ℝ) ^ k)) :=
            (Real.rpow_add zero_lt_two _ _).symm
        _ = (2 : ℝ) ^ (-3 : ℝ) := by congr 1; ring
        _ = 1 / 8 := by norm_num
        _ ≤ ψ 0 := by linarith
    calc (d : ℝ) / (2 : ℝ) ^ k - 3
        = Real.logb 2 ((2 : ℝ) ^ ((d : ℝ) / (2 : ℝ) ^ k - 3)) := by
          rw [Real.logb_rpow zero_lt_two (by norm_num)]
      _ ≤ Q := Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
  have hd_ge_sqrt : Real.sqrt (m : ℝ) / 3 ≤ (d : ℝ) := by
    have hns : m ≤ 6 * d ^ 2 := card_le_six_mul_approxDegreeSign_or_sq m
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
    nlinarith [sq_nonneg (d : ℝ)]
  have hQ_ge_sqrt : (1 / 6 : ℝ) * Real.sqrt (m : ℝ) / (2 : ℝ) ^ k ≤ Q := by
    have h1 : Real.sqrt (m : ℝ) / (3 * (2 : ℝ) ^ k) ≤ (d : ℝ) / (2 : ℝ) ^ k := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hd_ge_sqrt
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      nlinarith
    have h2 : (3 : ℝ) ≤ Real.sqrt (m : ℝ) / (6 * (2 : ℝ) ^ k) := by
      have : (18 : ℝ) * (2 : ℝ) ^ k ≤ Real.sqrt (m : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hscale
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : Real.sqrt (m : ℝ) / (3 * (2 : ℝ) ^ k) - 3 =
        (1 / 6 : ℝ) * Real.sqrt (m : ℝ) / (2 : ℝ) ^ k +
          (Real.sqrt (m : ℝ) / (6 * (2 : ℝ) ^ k) - 3) := by ring
    linarith
  have hL_le4 : Real.logb 2 (2 / jointProb P F H false false) ≤ 4 := by
    have hle16 : 2 / jointProb P F H false false ≤ (2 : ℝ) ^ 4 := by
      rw [hα_eq, div_le_iff₀ (by linarith)]; norm_num; linarith
    calc Real.logb 2 (2 / jointProb P F H false false)
        ≤ Real.logb 2 ((2 : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le one_lt_two (by rw [hα_eq]; positivity) hle16
      _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  constructor
  · intro c hc
    have hn := corollary_4_2_nondet F H P (by rw [hα_eq]; linarith)
      (by rw [hβ_eq, zero_add]; exact hD_pos) hc
    exact hQ_ge_sqrt.trans hn
  · intro c hc
    have hma := corollary_4_2_ma F H P (by rw [hα_eq]; linarith)
      (by rw [hβ_eq, zero_add]; exact hD_pos) hc
    set S : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((k : ℝ) / 2)
    have hS_sq : S ^ 2 = Real.sqrt (m : ℝ) / (2 : ℝ) ^ k := by
      dsimp only [S]
      rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
        ← Real.rpow_mul (Nat.cast_nonneg m), ← Real.rpow_mul zero_le_two,
        show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num,
        show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring,
        Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hS_nonneg : 0 ≤ S := by positivity
    have hS_ge3 : 3 ≤ S := by
      have : (3 : ℝ) ^ 2 ≤ S ^ 2 := by rw [hS_sq]; linarith
      nlinarith only [this, hS_nonneg]
    have hsqrtQ_ge : (1 / 320 : ℝ) * S ≤ Real.sqrt Q / 7 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
      refine Real.le_sqrt_of_sq_le ?_
      calc ((1 / 320 : ℝ) * S * 7) ^ 2 = (49 / 102400 : ℝ) * S ^ 2 := by ring
        _ ≤ (1 / 6 : ℝ) * S ^ 2 := by nlinarith only [sq_nonneg S]
        _ = (1 / 6 : ℝ) * Real.sqrt (m : ℝ) / (2 : ℝ) ^ k := by rw [hS_sq]; ring
        _ ≤ Q := hQ_ge_sqrt
    have hlinQ_ge : (1 / 320 : ℝ) * S ≤
      Q / (38 * Real.logb 2 (2 / jointProb P F H false false)) := by
      have hL_pos : 0 < Real.logb 2 (2 / jointProb P F H false false) := by
        have hα_le1 : jointProb P F H false false ≤ 1 := jointProb_le_one P F H false false
        have h2ge : (2 : ℝ) ≤ 2 / jointProb P F H false false := by
          rw [le_div_iff₀ (by rw [hα_eq]; linarith)]; linarith
        calc (0 : ℝ) < 1 := zero_lt_one
          _ = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
          _ ≤ Real.logb 2 (2 / jointProb P F H false false) :=
              Real.logb_le_logb_of_le one_lt_two (by norm_num) h2ge
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1 / 320 : ℝ) * S * (38 * Real.logb 2 (2 / jointProb P F H false false)) ≤
          (1 / 320 : ℝ) * S * (38 * 4) := by gcongr
      have h2 : (1 / 320 : ℝ) * S * (38 * 4) ≤ (1 / 6 : ℝ) * S ^ 2 := by
        nlinarith only [hS_ge3, hS_nonneg]
      have h3 : (1 / 6 : ℝ) * S ^ 2 ≤ Q := by
        rw [hS_sq, ← mul_div_assoc]; exact hQ_ge_sqrt
      exact h1.trans (h2.trans h3)
    rw [mul_div_assoc]
    exact (le_min hsqrtQ_ge hlinQ_ge).trans hma

/-! ### Multiparty disjointness and `k = Θ(log log n)` separation -/

/-- The `k`-party disjointness function `DISJ(x_1, ..., x_k) = ⋁_{j < n} ⋀_{i < k} x_{i, j}`
(`paper.md:557`). Under the sign convention `true = -1`, `false = +1`, `DISJ = false (+1)` iff the
`k` sets have empty common intersection. -/
@[expose] def multipartyDisj (k n : ℕ) (x : Fin k → BitString n) : Bool :=
  decide (∃ j : Fin n, ∀ i : Fin k, x i j = true)

/-- Efficient nondeterministic NOF protocol for multiparty disjointness (`k ≥ 2`): guess a common
coordinate `j < n` in `Nat.clog 2 n` bits; player `0` checks `∀ i ≠ 0, x_i j = true` (1 bit) and
player `1` outputs `x_0 j` (1 bit), giving `N(DISJ_{k, n}) ≤ Nat.clog 2 n + 2`. -/
theorem nondetComplexity_multipartyDisj_le {k n : ℕ} (hk : 2 ≤ k) :
    nondetComplexity (multipartyDisj k n) ≤ Nat.clog 2 n + 2 := by
  let g := Nat.clog 2 n
  let eFin : BitString g ≃ Fin (2 ^ g) :=
    (Fintype.equivFin (BitString g)).trans (finCongr (card_bitString g))
  let dec (w : BitString g) : ℕ := (eFin w).val
  have hlt : n ≤ 2 ^ g := Nat.le_pow_clog one_lt_two n
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  have hp01 : p1 ≠ p0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [p0, p1])
  let check0 (w : BitString g) (v : NOF.View (fun _ : Fin k => BitString n) p0) : Bool :=
    if h : dec w < n then
      decide (∀ i : {i : Fin k // i ≠ p0}, v i ⟨dec w, h⟩ = true)
    else false
  let check1 (w : BitString g) (v : NOF.View (fun _ : Fin k => BitString n) p1) : Bool :=
    if h : dec w < n then v ⟨p0, hp01.symm⟩ ⟨dec w, h⟩ else false
  let Q : NondetProtocol (fun _ : Fin k => BitString n) :=
    { guessBits := g
      commBits := 2
      proto := fun w =>
        NOF.Protocol.speak p0 (check0 w) (.output false)
          (NOF.Protocol.speak p1 (check1 w) (.output false) (.output true))
      depth_le := fun _ => by simp }
  have hQ : Q.Solves (multipartyDisj k n) := by
    refine ⟨fun x htrue => ?_, fun x hfalse w => ?_⟩
    · simp only [multipartyDisj, decide_eq_true_eq] at htrue
      obtain ⟨j, hj⟩ := htrue
      let w : BitString g := eFin.symm ⟨j.val, lt_of_lt_of_le j.isLt hlt⟩
      refine ⟨w, ?_⟩
      have hdec : dec w = j.val := by simp [dec, w]
      have h0 : check0 w (NOF.view p0 x) = true := by
        simp [check0, hdec, j.isLt, hj]
      have h1 : check1 w (NOF.view p1 x) = true := by
        simpa [check1, hdec, j.isLt] using hj p0
      simp [Q, h0, h1]
    · simp only [multipartyDisj, decide_eq_false_iff_not, not_exists, not_forall] at hfalse
      simp only [Q, NOF.Protocol.run_speak, NOF.Protocol.run_output]
      cases h0 : check0 w (NOF.view p0 x)
      · rfl
      · simp only [Bool.cond_true]
        have hltw : dec w < n := by
          by_contra hge
          simp [check0, hge] at h0
        have hall_ne : ∀ i : {i : Fin k // i ≠ p0}, x i.1 ⟨dec w, hltw⟩ = true := by
          simp only [check0, hltw, ↓reduceDIte, NOF.view] at h0
          exact of_decide_eq_true h0
        obtain ⟨i₀, hi₀⟩ := hfalse ⟨dec w, hltw⟩
        have hi₀_eq : i₀ = p0 := by
          by_contra hne
          exact hi₀ (hall_ne ⟨i₀, hne⟩)
        subst hi₀_eq
        have hbit : x p0 ⟨dec w, hltw⟩ = false := Bool.eq_false_iff.mpr hi₀
        have h1 : check1 w (NOF.view p1 x) = false := by
          simpa [check1, hltw] using hbit
        simp [h1]
  exact (nondetComplexity_le_cost hQ).trans (by simp [Q, NondetProtocol.cost_eq_add, g])

/-- The `(k + 1, m * M, m, OR_m)`-pattern tensor is a subfunction of `(k + 1)`-party disjointness
on any `n ≥ m * M ^ k` bits (`paper.md:554-558`), giving `N(-F) ≤ N(-DISJ)` and
`MA_ε(-F) ≤ MA_ε(-DISJ)`. -/
theorem patternTensorOR_subfunction_disj {k m M n : ℕ} (hn : m * M ^ k ≤ n) :
    coNondetComplexity (patternTensorFun (k := k) (M := M) (orFun m)) ≤
      coNondetComplexity (multipartyDisj (k + 1) n) ∧
    ∀ ε : ℝ, maComplexity ε (fun u => !patternTensorFun (k := k) (M := M) (orFun m) u) ≤
      maComplexity ε (fun x => !multipartyDisj (k + 1) n x) := by
  classical
  let e : PatternTensorCoord k m M ≃ Fin (m * M ^ k) :=
    (Fintype.equivFin (PatternTensorCoord k m M)).trans (finCongr (by simp [PatternTensorCoord]))
  let g : ∀ i : Fin (k + 1), PatternTensorInput k m M i → BitString n :=
    Fin.cases
      (fun x a => if ha : a.val < m * M ^ k then x.val (e.symm ⟨a.val, ha⟩) else false)
      (fun j V a => if ha : a.val < m * M ^ k then
          decide ((e.symm ⟨a.val, ha⟩).2 j = V.val (e.symm ⟨a.val, ha⟩).1)
        else false)
  have hred (u : ∀ i, PatternTensorInput k m M i) :
      multipartyDisj (k + 1) n (fun i => g i (u i)) =
        patternTensorFun (k := k) (M := M) (orFun m) u := by
    apply Bool.eq_iff_iff.mpr
    simp only [multipartyDisj, patternTensorFun, orFun_eq_true_iff, patternTensorRestrict,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha⟩
      have h0 := ha 0
      have hlt : a.val < m * M ^ k := by
        by_contra hge
        simp [g, hge] at h0
      set p := e.symm ⟨a.val, hlt⟩
      have h0' : (u 0).val p = true := by simpa [g, hlt, p] using h0
      have hp2 : p.2 = fun j : Fin k => (u j.succ).val p.1 := by
        funext j
        have hj := ha j.succ
        simpa [g, hlt, p] using hj
      have hpeq : (p.1, fun j : Fin k => (u j.succ).val p.1) = p := Prod.ext rfl hp2.symm
      exact ⟨p.1, by rw [hpeq]; exact h0'⟩
    · rintro ⟨r, hr⟩
      let p : PatternTensorCoord k m M := (r, fun j => (u j.succ).val r)
      let a : Fin n := ⟨(e p).val, lt_of_lt_of_le (e p).isLt hn⟩
      refine ⟨a, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simp only [g, a, Fin.cases_zero, (e p).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        exact hr
      · intro j
        simp only [g, a, Fin.cases_succ, (e p).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
          p, decide_eq_true_eq]
  have hneg : (fun u => !patternTensorFun (k := k) (M := M) (orFun m) u) =
      fun u => !multipartyDisj (k + 1) n (fun i => g i (u i)) := by
    funext u; rw [hred]
  refine ⟨?_, fun ε => ?_⟩
  · rw [coNondetComplexity_eq, coNondetComplexity_eq, hneg]
    exact nondetComplexity_comp_le g (fun x => !multipartyDisj (k + 1) n x)
  · rw [hneg]
    exact maComplexity_comp_le ε g (fun x => !multipartyDisj (k + 1) n x)

/-- **Section 6 Disjointness Separation** (`paper.md:560`): for any player count function
`k : ℕ → ℕ` with `2 ≤ k(n)` and `k(n) ≤ (1 / 2) log₂ log₂ n` for all sufficiently large `n`, the
negated multiparty disjointness family `fun n x => !multipartyDisj (k n) n x` lies in
`coNP_k^{cc} \ MA_k^{cc}`, establishing `coNP_k^{cc} ⊈ MA_k^{cc}`, `NP_k^{cc} ≠ coNP_k^{cc}`,
and `coNP_k^{cc} ⊈ BPP_k^{cc}`. -/
theorem disjointness_separation_loglog (k : ℕ → ℕ)
    (hk_lo : ∃ N₁, ∀ n ≥ N₁, 2 ≤ k n)
    (hk_hi : ∃ N₂, ∀ n ≥ N₂, (k n : ℝ) ≤ (1 / 2) * Real.logb 2 (Real.logb 2 n)) :
    let F : CommFamily k := fun n x => !multipartyDisj (k n) n x
    F ∈ coNPcc k ∧ F ∉ MAcc k ∧
      ¬ (coNPcc k ⊆ MAcc k) ∧ NPcc k ≠ coNPcc k ∧ ¬ (coNPcc k ⊆ BPPcc k) := by
  classical
  dsimp only
  let F : CommFamily k := fun n x => !multipartyDisj (k n) n x
  obtain ⟨N₁, hN₁⟩ := hk_lo
  obtain ⟨N₂, hN₂⟩ := hk_hi
  have hF_coNP : F ∈ coNPcc k := by
    let c₀ : ℝ := max (N₁ : ℝ) 4
    refine ⟨c₀, by have := le_max_right (N₁ : ℝ) 4; linarith, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := by
      have : (N₁ : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      exact_mod_cast this.le
    have hn4 : 4 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hlog2 : 2 ≤ Real.logb 2 n := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 2) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
    have hco : coNondetComplexity (F n) ≤ Nat.clog 2 n + 2 := by
      rw [coNondetComplexity_eq]
      have hneg : (fun x => !F n x) = multipartyDisj (k n) n := by funext x; simp [F]
      rw [hneg]
      exact nondetComplexity_multipartyDisj_le (hN₁ n hn1)
    refine ⟨Nat.clog 2 n + 2, hco, ?_⟩
    have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h0 | hpos
      · rw [h0]; norm_num; linarith
      · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
          (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Nat.sub_lt hpos Nat.zero_lt_one)
        have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
          calc ((Nat.clog 2 n - 1 : ℕ) : ℝ)
              = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
            _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by positivity)
                (by exact_mod_cast hlt.le)
        rw [Nat.cast_sub hpos] at hlog_lt
        push_cast at hlog_lt
        linarith
    have hle_cu : (Nat.clog 2 n + 2 : ℝ) ≤ (Real.logb 2 n) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : (4 : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
      nlinarith
    have hle_c : (Real.logb 2 n) ^ (3 : ℝ) ≤ (Real.logb 2 n) ^ c₀ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (le_trans (by norm_num : (3 : ℝ) ≤ 4) (le_max_right _ _))
    push_cast
    exact hle_cu.trans hle_c
  have hF_not_MA : F ∉ MAcc k := by
    rintro ⟨C, hC1, hC⟩
    -- Let `u = log₂ n`. As `u → ∞`, `u / (log₂ u)² → ∞`, beating all lower-order terms.
    have hlim_u : Filter.Tendsto (fun u : ℝ => (Real.log u) ^ (2 : ℝ) / u ^ ((1 : ℝ) / 2))
        Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    have hlim_logn :
        Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
      have hlog : Filter.Tendsto (fun x : ℝ => Real.log x / Real.log 2) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two)
      exact hlog.comp tendsto_natCast_atTop_atTop
    have hlim_ratio : Filter.Tendsto
        (fun n : ℕ => (Real.log (Real.logb 2 n)) ^ (2 : ℝ) / (Real.logb 2 n) ^ ((1 : ℝ) / 2))
        Filter.atTop (nhds 0) := hlim_u.comp hlim_logn
    have hthresh : (0 : ℝ) < (Real.log 2) ^ (2 : ℝ) / (64 * (C + 10)) := by
      have := Real.log_pos one_lt_two
      positivity
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hlim_ratio.eventually (gt_mem_nhds hthresh))
    obtain ⟨N₅, hN₅⟩ := Filter.eventually_atTop.mp
      (hlim_logn.eventually_ge_atTop (max ((64 * (C + 10)) ^ 2) 10000))
    let n := max (max (max N₁ N₂) (max N₃ N₅)) (Nat.ceil C + 16)
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hn5 : N₅ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hnC : C < (n : ℝ) := by
      have : (Nat.ceil C + 16 : ℕ) ≤ n := le_max_right _ _
      have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have : (Nat.ceil C : ℝ) + 16 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn16 : 16 ≤ n := le_trans (Nat.le_add_left 16 _) (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set u : ℝ := Real.logb 2 n
    have hu_big : max ((64 * (C + 10)) ^ 2) 10000 ≤ u := hN₅ n hn5
    have hu_ge10000 : 10000 ≤ u := le_trans (le_max_right _ _) hu_big
    have hu_ge_sq : (64 * (C + 10)) ^ 2 ≤ u := le_trans (le_max_left _ _) hu_big
    have hu_pos : 0 < u := by linarith
    have hsqrt_u : 64 * (C + 10) ≤ u ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hu_ge_sq
    have hlog2u_sq : (Real.logb 2 u) ^ 2 ≤ u ^ ((1 : ℝ) / 2) / (64 * (C + 10)) := by
      have hratio := hN₃ n hn3
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogb_sq : (Real.logb 2 u) ^ 2 = (Real.log u) ^ (2 : ℝ) / (Real.log 2) ^ (2 : ℝ) := by
        rw [Real.logb, div_pow, ← Real.rpow_natCast (Real.log u) 2,
          ← Real.rpow_natCast (Real.log 2) 2]
        norm_num
      have h1 : (Real.log u) ^ (2 : ℝ) <
          (Real.log 2) ^ (2 : ℝ) / (64 * (C + 10)) * u ^ ((1 : ℝ) / 2) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos hu_pos _)).mp hratio
      rw [hlogb_sq, div_le_iff₀ (Real.rpow_pos_of_pos hlog2_pos _)]
      have hmul : (Real.log 2) ^ (2 : ℝ) / (64 * (C + 10)) * u ^ ((1 : ℝ) / 2) =
          u ^ ((1 : ℝ) / 2) / (64 * (C + 10)) * (Real.log 2) ^ (2 : ℝ) := by ring
      linarith
    have hlog2u_pos : 1 ≤ Real.logb 2 u := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 u := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
    have hlog2u_le : Real.logb 2 u ≤ u ^ ((1 : ℝ) / 2) / (64 * (C + 10)) := by
      have : Real.logb 2 u ≤ (Real.logb 2 u) ^ 2 := by nlinarith
      linarith
    -- Now set `kp = k n`, `k0 = kp - 1 ≥ 1`, and `m = M = ⌊2 ^ (u / (2 * kp))⌋`.
    set kp : ℕ := k n
    have hkp2 : 2 ≤ kp := hN₁ n hn1
    set k0 : ℕ := kp - 1
    have hk0_ge1 : 1 ≤ k0 := by omega
    have hkp_eq : k0 + 1 = kp := by omega
    have hkp_ub : (kp : ℝ) ≤ (1 / 2) * Real.logb 2 u := hN₂ n hn2
    have hkp_pos : (0 : ℝ) < (kp : ℝ) := by exact_mod_cast (by omega : 0 < kp)
    have h2kp_le : (2 : ℝ) ^ kp ≤ u ^ ((1 : ℝ) / 2) := by
      calc (2 : ℝ) ^ kp = (2 : ℝ) ^ (kp : ℝ) := (Real.rpow_natCast 2 kp).symm
        _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 u) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hkp_ub
        _ = ((2 : ℝ) ^ Real.logb 2 u) ^ ((1 : ℝ) / 2) := by
            rw [mul_comm, Real.rpow_mul zero_le_two]
        _ = u ^ ((1 : ℝ) / 2) := by rw [Real.rpow_logb zero_lt_two (by norm_num) hu_pos]
    set E : ℝ := u / (2 * (kp : ℝ))
    have hE_ge : 64 * (C + 10) * u ^ ((1 : ℝ) / 2) ≤ E := by
      -- Since `kp ≤ (1/2) log₂ u ≤ u^(1/2) / (128 (C + 10))`, `u / (2 kp) ≥ 64 (C + 10) u^(1/2)`.
      have h2kp_ub : 2 * (kp : ℝ) ≤ u ^ ((1 : ℝ) / 2) / (64 * (C + 10)) := by linarith
      have hu_eq : u = u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [show E = u / (2 * (kp : ℝ)) from rfl, le_div_iff₀ (by positivity)]
      have hmul : 64 * (C + 10) * u ^ ((1 : ℝ) / 2) * (2 * (kp : ℝ)) ≤
          64 * (C + 10) * u ^ ((1 : ℝ) / 2) * (u ^ ((1 : ℝ) / 2) / (64 * (C + 10))) := by gcongr
      have hsimp : 64 * (C + 10) * u ^ ((1 : ℝ) / 2) * (u ^ ((1 : ℝ) / 2) / (64 * (C + 10))) =
        u := by
        have hne : (64 * (C + 10) : ℝ) ≠ 0 := by linarith
        calc 64 * (C + 10) * u ^ ((1 : ℝ) / 2) * (u ^ ((1 : ℝ) / 2) / (64 * (C + 10)))
            = (64 * (C + 10) / (64 * (C + 10))) * (u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)) := by ring
          _ = u := by rw [div_self hne, one_mul, ← hu_eq]
      linarith
    have hE_lin : 640 * u ^ ((1 : ℝ) / 2) ≤ E := by
      have hu12_nn : (0 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by positivity
      nlinarith only [hE_ge, hC1, hu12_nn]
    have hu12_ge : (100 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hE_ge100 : 100 ≤ E := by linarith only [hE_lin, hu12_ge]
    set m : ℕ := Nat.floor ((2 : ℝ) ^ E)
    have h2E_ge : (2 : ℝ) ^ (100 : ℝ) ≤ (2 : ℝ) ^ E :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hE_ge100
    have hm_ge_half : (2 : ℝ) ^ (E - 1) ≤ (m : ℝ) := by
      have h1 : (2 : ℝ) ^ E - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ E); linarith
      have h2 : (2 : ℝ) ^ (E - 1) = (2 : ℝ) ^ E / 2 := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
      have hbig : (2 : ℝ) ≤ (2 : ℝ) ^ E := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      linarith
    have hm_pos : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (E - 1) :=
          Real.one_le_rpow one_le_two (by linarith)
        linarith
      exact_mod_cast this
    have hm_le_2E : (m : ℝ) ≤ (2 : ℝ) ^ E := Nat.floor_le (by positivity)
    -- Check `m * m ^ k0 ≤ n`.
    have hmn : m * m ^ k0 ≤ n := by
      have hreal : ((m * m ^ k0 : ℕ) : ℝ) ≤ (n : ℝ) := by
        calc ((m * m ^ k0 : ℕ) : ℝ) = (m : ℝ) ^ kp := by
              rw [← hkp_eq, pow_succ']; push_cast; rfl
          _ ≤ ((2 : ℝ) ^ E) ^ kp := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2E kp
          _ = (2 : ℝ) ^ (E * (kp : ℝ)) := by
            rw [← Real.rpow_natCast _ kp, ← Real.rpow_mul zero_le_two]
          _ = (2 : ℝ) ^ (u / 2) := by
              congr 1; dsimp only [E]; field_simp
          _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = (n : ℝ) := Real.rpow_logb zero_lt_two (by norm_num) hn_pos
      exact_mod_cast hreal
    -- Check the two hypotheses of Theorem 6.2 (`m = M`).
    set d := approxDegreeSign (1 / 3) (fun z => signVal (orFun m z))
    have hd_ge_sqrt : Real.sqrt (m : ℝ) / 3 ≤ (d : ℝ) := by
      have hns : m ≤ 6 * d ^ 2 := card_le_six_mul_approxDegreeSign_or_sq m
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
      nlinarith [sq_nonneg (d : ℝ)]
    have h2k0_le : (2 : ℝ) ^ k0 ≤ u ^ ((1 : ℝ) / 2) / 2 := by
      have : (2 : ℝ) ^ kp = 2 * (2 : ℝ) ^ k0 := by rw [← hkp_eq, pow_succ']
      linarith
    have hsqrtm_ge : (2 : ℝ) ^ ((E - 1) / 2) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (2 : ℝ) ^ ((E - 1) / 2) = ((2 : ℝ) ^ (E - 1)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul zero_le_two]; ring_nf
        _ ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hm_ge_half (by norm_num)
    have hN_cond : 4 * Real.exp 1 * (m : ℝ) ^ 2 * (k0 : ℝ) * (2 : ℝ) ^ (2 ^ k0) / (d : ℝ) ≤
        ((m * m : ℕ) : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : (0 : ℝ) < Real.sqrt (m : ℝ) / 3 := by
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          positivity
        linarith
      rw [div_le_iff₀ hd_pos, Nat.cast_mul, ← sq]
      suffices hcancel : 4 * Real.exp 1 * (k0 : ℝ) * (2 : ℝ) ^ (2 ^ k0) ≤ (d : ℝ) by
        nlinarith [sq_nonneg (m : ℝ)]
      have he4 : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [← Real.exp_neg, show (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.exp_add]
          nlinarith only [h1]
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
        rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h3; linarith
      have hk0_le_2k0 : (k0 : ℝ) ≤ (2 : ℝ) ^ k0 := by exact_mod_cast Nat.lt_two_pow_self.le
      have h12 : 4 * Real.exp 1 * (k0 : ℝ) * (2 : ℝ) ^ (2 ^ k0) ≤
          (2 : ℝ) ^ (4 + u ^ ((1 : ℝ) / 2) + u ^ ((1 : ℝ) / 2) / 2) := by
        have h1 : 4 * Real.exp 1 ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num; linarith
        have h2 : (k0 : ℝ) ≤ (2 : ℝ) ^ (u ^ ((1 : ℝ) / 2)) := by
          have : (k0 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by linarith
          calc (k0 : ℝ) ≤ (2 : ℝ) ^ k0 := hk0_le_2k0
            _ = (2 : ℝ) ^ (k0 : ℝ) := (Real.rpow_natCast 2 k0).symm
            _ ≤ (2 : ℝ) ^ (u ^ ((1 : ℝ) / 2)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two this
        have h3 : (2 : ℝ) ^ (2 ^ k0) ≤ (2 : ℝ) ^ (u ^ ((1 : ℝ) / 2) / 2) := by
          rw [← Real.rpow_natCast 2 (2 ^ k0)]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast; exact h2k0_le
        calc 4 * Real.exp 1 * (k0 : ℝ) * (2 : ℝ) ^ (2 ^ k0)
            ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (u ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ (u ^ ((1 : ℝ) / 2) / 2)
              := by gcongr
          _ = (2 : ℝ) ^ (4 + u ^ ((1 : ℝ) / 2) + u ^ ((1 : ℝ) / 2) / 2) := by
              rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      have h3_le : (3 : ℝ) * (2 : ℝ) ^ (4 + u ^ ((1 : ℝ) / 2) + u ^ ((1 : ℝ) / 2) / 2) ≤
          (2 : ℝ) ^ ((E - 1) / 2) := by
        calc (3 : ℝ) * (2 : ℝ) ^ (4 + u ^ ((1 : ℝ) / 2) + u ^ ((1 : ℝ) / 2) / 2)
            ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (4 + u ^ ((1 : ℝ) / 2) + u ^ ((1 : ℝ) / 2) / 2) := by
              gcongr; norm_num
          _ = (2 : ℝ) ^ (6 + u ^ ((1 : ℝ) / 2) + u ^ ((1 : ℝ) / 2) / 2) := by
              rw [← Real.rpow_add zero_lt_two]; congr 1; ring
          _ ≤ (2 : ℝ) ^ ((E - 1) / 2) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hE_lin, hu12_ge])
      linarith
    have hscale : 18 ≤ Real.sqrt (m : ℝ) / (2 : ℝ) ^ k0 := by
      rw [le_div_iff₀ (by positivity)]
      calc 18 * (2 : ℝ) ^ k0
          ≤ (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (k0 : ℝ) := by
            rw [Real.rpow_natCast]; gcongr; norm_num
        _ = (2 : ℝ) ^ (5 + (k0 : ℝ)) := (Real.rpow_add zero_lt_two _ _).symm
        _ ≤ (2 : ℝ) ^ ((E - 1) / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hk0_le : (k0 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by
              have h1 : (k0 : ℝ) ≤ (2 : ℝ) ^ k0 := by
                exact_mod_cast (Nat.lt_two_pow_self (n := k0)).le
              linarith only [h1, h2k0_le, hu12_ge]
            linarith only [hE_lin, hu12_ge, hk0_le]
        _ ≤ Real.sqrt (m : ℝ) := hsqrtm_ge
    -- Apply Theorem 6.2 and the subfunction reduction to `F n = !DISJ_{kp, n}`!
    obtain ⟨cost, hcost_le, hcost_log⟩ := hC n hnC
    let e_fin : Fin (k0 + 1) ≃ Fin kp := finCongr hkp_eq
    have hma_disj_k0 : maComplexityStd (fun x => !multipartyDisj (k0 + 1) n x) ≤ cost := by
      have hrew : (fun x : Fin (k0 + 1) → BitString n => !multipartyDisj (k0 + 1) n x) =
          fun x => F n (fun i => x (e_fin.symm i)) := by
        funext x
        simp only [F, multipartyDisj]
        congr 1
        refine decide_eq_decide.mpr ⟨fun ⟨j, hj⟩ => ⟨j, fun i => hj (e_fin.symm i)⟩,
          fun ⟨j, hj⟩ => ⟨j, fun i => by simpa using hj (e_fin i)⟩⟩
      rw [hrew]
      exact (maComplexity_reindex_le (1 / 3) e_fin (F n)).trans hcost_le
    have hma_pt :
        maComplexityStd (fun u => !patternTensorFun (k := k0) (M := m) (orFun m) u) ≤ cost :=
      ((patternTensorOR_subfunction_disj hmn).2 (1 / 3)).trans hma_disj_k0
    have h62 := (theorem_6_2 hk0_ge1 hm_pos hm_pos hN_cond hscale).2 cost hma_pt
    have hm14_ge : (2 : ℝ) ^ ((E - 1) / 4) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (2 : ℝ) ^ ((E - 1) / 4) = ((2 : ℝ) ^ (E - 1)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul zero_le_two]; ring_nf
        _ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hm_ge_half (by norm_num)
    have huC_le : u ^ C ≤ (2 : ℝ) ^ (C * Real.logb 2 u) := by
      rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hu_pos]
    have hcontra : u ^ C < (1 / 320 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((k0 : ℝ) / 2) := by
      have hlt_exp : C * Real.logb 2 u + 10 + (k0 : ℝ) / 2 < (E - 1) / 4 := by
        have hk0_le_u : (k0 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by
          have h1 : (k0 : ℝ) ≤ (2 : ℝ) ^ k0 := by exact_mod_cast Nat.lt_two_pow_self.le
          linarith only [h1, h2k0_le, hu12_ge]
        have hClog_le : C * Real.logb 2 u ≤ u ^ ((1 : ℝ) / 2) := by
          have h1 : C * Real.logb 2 u ≤ C * (u ^ ((1 : ℝ) / 2) / (64 * (C + 10))) := by gcongr
          have h2 : C / (64 * (C + 10)) ≤ 1 := by
            rw [div_le_one (by linarith only [hC1])]; linarith only [hC1]
          calc C * Real.logb 2 u
              ≤ (C / (64 * (C + 10))) * u ^ ((1 : ℝ) / 2) := by
                have heq : C * (u ^ ((1 : ℝ) / 2) / (64 * (C + 10))) =
                    (C / (64 * (C + 10))) * u ^ ((1 : ℝ) / 2) := by ring
                linarith only [h1, heq]
            _ ≤ 1 * u ^ ((1 : ℝ) / 2) := by gcongr
            _ = u ^ ((1 : ℝ) / 2) := one_mul _
        linarith only [hE_lin, hu12_ge, hk0_le_u, hClog_le]
      have hpow_lt : (2 : ℝ) ^ (C * Real.logb 2 u + 10 + (k0 : ℝ) / 2) < (2 : ℝ) ^ ((E - 1) / 4) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_exp
      have hmul_lt : u ^ C * (320 * (2 : ℝ) ^ ((k0 : ℝ) / 2)) < (m : ℝ) ^ ((1 : ℝ) / 4) := by
        calc u ^ C * (320 * (2 : ℝ) ^ ((k0 : ℝ) / 2))
            ≤ (2 : ℝ) ^ (C * Real.logb 2 u) * ((2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ ((k0 : ℝ) / 2)) := by
              gcongr; norm_num
          _ = (2 : ℝ) ^ (C * Real.logb 2 u + 10 + (k0 : ℝ) / 2) := by
              rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; ring_nf
          _ < (2 : ℝ) ^ ((E - 1) / 4) := hpow_lt
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := hm14_ge
      rw [lt_div_iff₀ (by positivity)]
      linarith only [hmul_lt]
    linarith only [h62, hcost_log, hcontra]
  exact ⟨hF_coNP, hF_not_MA, fun hsub => hF_not_MA (hsub hF_coNP),
    fun heq => hF_not_MA (NPcc_subset_MAcc k (heq.symm ▸ hF_coNP)),
    fun hsub => hF_not_MA (BPPcc_subset_MAcc k (hsub hF_coNP))⟩

end Papers.toc_v006a010
