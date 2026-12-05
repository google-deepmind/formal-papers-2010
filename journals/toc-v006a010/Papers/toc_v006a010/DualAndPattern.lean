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

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Complex.Exponential
public import Papers.toc_v006a010.Defs
public import Papers.toc_v006a010.Discrepancy
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.NOF.TwoParty
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate-Degree Duality, Two-Party Pattern Matrices, and Dual Polynomial for OR

This module formalizes Section 3.2 and Theorem 5.1 of Gavinsky and Sherstov (2010), together with
the general Fourier-cancellation and `L¹`-expectation bounds reused in Sections 5 and 6.

## Main definitions

* `Papers.«toc-v006a010».patternMatrixFun`: the two-party pattern matrix `F(x, V) = f(x|_V)`.
* `Papers.«toc-v006a010».patternMatrixDist`: the lifted pattern distribution
  `P(x, V) = 2 ^ (-N + n) * binom(N, n)⁻¹ * μ(x|_V)`.

## Main results

* `Papers.«toc-v006a010».fact_3_5`: LP-duality characterization of `ε`-approximate degree via
  Farkas' lemma (`paper.md:193-201`).
* `Papers.«toc-v006a010».expect_prod_comp_eq_zero_of_unique_coords`: general Fourier-cancellation
  lemma for products of high-degree-supported functions composed with coordinate embeddings.
* `Papers.«toc-v006a010».abs_expect_prod_comp_le_two_pow_neg_card_union`: general `L¹` bound
  `≤ 2 ^ (-|⋃ range(ι_u)|)` from Proposition 2.1.
* `Papers.«toc-v006a010».theorem_3_6`: two-party pattern matrix discrepancy bound
  `disc_P(H) ≤ (4 e n² / (N d)) ^ (d / 2)` (`paper.md:205-221`).
* `Papers.«toc-v006a010».theorem_3_7`: two-party pattern matrix randomized communication lower
  bound (`paper.md:224-262`).
* `Papers.«toc-v006a010».theorem_5_1`: dual polynomial for `OR_m` with pure high degree `Ω(√m)`
  and `ψ(0) > 1 / 6` (`paper.md:381-405`).
-/

public section

namespace Papers.toc_v006a010

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### Fact 3.5: Dual polynomial characterization of approximate degree -/

/-- **Fact 3.5** (`paper.md:193-201`): for `ε ≥ 0` and `f : {0, 1}^n → ℝ` with
`d = approxDegreeSign ε f ≥ 1`, there exists `ψ : {0, 1}^n → ℝ` such that
`fourierCoeff ψ S = 0` for all `|S| < d`, `∑ z, |ψ z| = 1`, and `∑ z, ψ z * f z > ε`. -/
theorem fact_3_5 {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BitString n → ℝ)
    (hd : 1 ≤ approxDegreeSign ε f) :
    ∃ ψ : BitString n → ℝ,
      (∀ S : Finset (Fin n), #S < approxDegreeSign ε f → fourierCoeff ψ S = 0) ∧
      (∑ z : BitString n, |ψ z| = 1) ∧
      ε < ∑ z : BitString n, ψ z * f z := by
  classical
  set d := approxDegreeSign ε f
  let Row := BitString n ⊕ BitString n
  let Col := {S : Finset (Fin n) // #S < d}
  let A : Matrix Row Col ℝ := Matrix.of fun r S =>
    match r with
    | .inl z => chi ℝ S.1 z
    | .inr z => -chi ℝ S.1 z
  let b : Row → ℝ := fun r =>
    match r with
    | .inl z => f z + ε
    | .inr z => -f z + ε
  have hinfeas : ¬∃ c : Col → ℝ, Matrix.mulVec A c ≤ b := by
    rintro ⟨c, hc⟩
    let p : BitString n → ℝ := fun z => ∑ S : Col, c S * chi ℝ S.1 z
    have hp_mem : p ∈ lowDegree ℝ (Fin n) (d - 1) := by
      have hp_eq : p = ∑ S : Col, c S • chi ℝ S.1 := by
        funext z; simp [p]
      rw [hp_eq]
      refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
      exact lowDegree_mono (by have := S.2; omega) (chi_mem_lowDegree S.1)
    have hp_approx (z : BitString n) : |f z - p z| ≤ ε := by
      have h1 : Matrix.mulVec A c (.inl z) ≤ b (.inl z) := hc (.inl z)
      have h2 : Matrix.mulVec A c (.inr z) ≤ b (.inr z) := hc (.inr z)
      have h1' : p z ≤ f z + ε := by
        simpa [A, b, p, Matrix.mulVec, dotProduct, mul_comm] using h1
      have h2' : -p z ≤ -f z + ε := by
        have hsum : Matrix.mulVec A c (.inr z) = -p z := by
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, p, neg_mul, sum_neg_distrib]
          congr 1
          exact sum_congr rfl fun S _ => mul_comm _ _
        simpa [b, hsum] using h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact not_exists_mem_lowDegree_of_lt_approxDegreeSign (by omega : d - 1 < d)
      ⟨p, hp_mem, hp_approx⟩
  obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinfeas
  let u : BitString n → ℝ := fun z => y (.inl z)
  let v : BitString n → ℝ := fun z => y (.inr z)
  let φ : BitString n → ℝ := fun z => v z - u z
  have hu0 (z : BitString n) : 0 ≤ u z := hy0 (.inl z)
  have hv0 (z : BitString n) : 0 ≤ v z := hy0 (.inr z)
  have hfour (S : Finset (Fin n)) (hS : #S < d) : fourierCoeff φ S = 0 := by
    have hcol : Matrix.vecMul y A ⟨S, hS⟩ = 0 := congrFun hyA ⟨S, hS⟩
    have hsum : ∑ z : BitString n, φ z * chi ℝ S z = 0 := by
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] at hcol
      simp only [A, Matrix.of_apply, mul_neg, sum_neg_distrib] at hcol
      have : ∑ z : BitString n, φ z * chi ℝ S z =
          (∑ z : BitString n, v z * chi ℝ S z) - ∑ z : BitString n, u z * chi ℝ S z := by
        simp only [φ, sub_mul, sum_sub_distrib]
      linarith
    rw [fourierCoeff_eq_sum, hsum, zero_div]
  have hcorr : ε * ∑ z : BitString n, (u z + v z) < ∑ z : BitString n, φ z * f z := by
    rw [dotProduct, Fintype.sum_sum_type] at hyb
    simp only [b] at hyb
    have h1 : ∑ z : BitString n, u z * (f z + ε) + ∑ z : BitString n, v z * (-f z + ε) =
        ε * (∑ z : BitString n, (u z + v z)) - ∑ z : BitString n, φ z * f z := by
      rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      simp only [φ, u, v]; ring
    linarith
  set L : ℝ := ∑ z : BitString n, |φ z|
  have hL_le : L ≤ ∑ z : BitString n, (u z + v z) := by
    refine sum_le_sum fun z _ => ?_
    have : |v z - u z| ≤ v z + u z := by
      rw [abs_le]; constructor <;> linarith [hu0 z, hv0 z]
    linarith
  have hL_nonneg : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hL_pos : 0 < L := by
    rcases lt_or_eq_of_le hL_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hφ0 : ∀ z : BitString n, φ z = 0 := fun z => by
        have hle : |φ z| ≤ 0 := by
          rw [hzero]
          exact single_le_sum (f := fun w => |φ w|) (fun _ _ => abs_nonneg _) (mem_univ z)
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      have hsum0 : ∑ z : BitString n, φ z * f z = 0 :=
        sum_eq_zero fun z _ => by simp [hφ0 z]
      have hnonneg : 0 ≤ ε * ∑ z : BitString n, (u z + v z) :=
        mul_nonneg hε (sum_nonneg fun z _ => add_nonneg (hu0 z) (hv0 z))
      linarith
  refine ⟨fun z => φ z / L, fun S hS => ?_, ?_, ?_⟩
  · have : (fun z => φ z / L) = fun z => L⁻¹ * φ z := funext fun z => by rw [div_eq_inv_mul]
    rw [this, fourierCoeff_const_mul, hfour S hS, mul_zero]
  · simp_rw [abs_div, abs_of_pos hL_pos]
    rw [← sum_div, div_self hL_pos.ne']
  · have hsum_div : ∑ z : BitString n, φ z / L * f z = (∑ z : BitString n, φ z * f z) / L := by
      rw [sum_div]
      exact sum_congr rfl fun z _ => by ring
    rw [hsum_div, lt_div_iff₀ hL_pos]
    have : ε * L ≤ ε * ∑ z : BitString n, (u z + v z) :=
      mul_le_mul_of_nonneg_left hL_le hε
    linarith

/-- Decompose any `ψ : {0, 1}^m → ℝ` with `∑ |ψ| = 1` as `ψ z = signVal (h z) * μ(z)`, where
`h z = false` (`+1`) whenever `ψ z ≥ 0`. -/
theorem exists_sign_pmf_of_sum_abs_eq_one {m : ℕ} {ψ : BitString m → ℝ}
    (hψ : ∑ z : BitString m, |ψ z| = 1) :
    ∃ (h : BitString m → Bool) (μ : PMF (BitString m)),
      (∀ z, ψ z = signVal (h z) * (μ z).toReal) ∧
      (∀ z, (μ z).toReal = |ψ z|) ∧
      (∀ z, 0 ≤ ψ z → h z = false) := by
  classical
  have hsum_enn : ∑ z : BitString m, ENNReal.ofReal |ψ z| = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), hψ, ENNReal.ofReal_one]
  let h : BitString m → Bool := fun z => decide (ψ z < 0)
  let μ : PMF (BitString m) := PMF.ofFintype (fun z => ENNReal.ofReal |ψ z|) hsum_enn
  refine ⟨h, μ, fun z => ?_, fun z => by simp [μ, ENNReal.toReal_ofReal (abs_nonneg _)],
    fun z hz => ?_⟩
  · have hμ : (μ z).toReal = |ψ z| := by simp [μ, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [hμ]
    by_cases hneg : ψ z < 0
    · simp [h, hneg, signVal, abs_of_neg hneg]
    · simp [h, hneg, signVal, abs_of_nonneg (not_lt.mp hneg)]
  · simp [h, not_lt.mpr hz]

/-! ### Theorem 5.1: Dual polynomial for `OR_m` -/

/-- **Theorem 5.1** (`paper.md:381-405`): for every `m ≥ 1`, there exists `ψ : {0, 1}^m → ℝ`
satisfying `∑ |ψ| = 1`, `fourierCoeff ψ S = 0` for all `|S| < d` where `d = deg_{1/3}(OR_m)`
obeys `m ≤ 6 * d ^ 2` (in particular for all `|S| < √(m / 6)`), and `ψ(0) > 1 / 6`. -/
theorem theorem_5_1 {m : ℕ} (hm : 1 ≤ m) :
    ∃ ψ : BitString m → ℝ,
      (∑ z : BitString m, |ψ z| = 1) ∧
      (∀ S : Finset (Fin m), #S < approxDegreeSign (1 / 3) (fun z => signVal (orFun m z)) →
        fourierCoeff ψ S = 0) ∧
      (∀ S : Finset (Fin m), (#S : ℝ) < Real.sqrt ((m : ℝ) / 6) → fourierCoeff ψ S = 0) ∧
      (1 / 6 : ℝ) < ψ 0 := by
  set d := approxDegreeSign (1 / 3) (fun z => signVal (orFun m z))
  have hns : m ≤ 6 * d ^ 2 := card_le_six_mul_approxDegreeSign_or_sq m
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hns
    omega
  obtain ⟨ψ, hfour, hnorm, hcorr⟩ := fact_3_5 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (fun z => signVal (orFun m z)) hd1
  have hzero_sum : ∑ z : BitString m, ψ z = 0 := by
    have h0 := hfour ∅ (by rw [card_empty]; exact hd1)
    rw [fourierCoeff_eq_sum] at h0
    have hpow : (2 : ℝ) ^ Fintype.card (Fin m) ≠ 0 := by positivity
    simpa [chi_empty] using (div_eq_zero_iff.mp h0).resolve_right hpow
  have hψ0 : (1 / 6 : ℝ) < ψ 0 := by
    have h2 : 2 * ψ 0 = ∑ z : BitString m, ψ z * (signVal (orFun m z) + 1) := by
      have hite : ∑ z : BitString m, ψ z * (signVal (orFun m z) + 1) =
          ∑ z : BitString m, if z = 0 then 2 * ψ z else 0 := by
        refine sum_congr rfl fun z _ => ?_
        rw [signVal_orFun_add_one]
        split_ifs <;> ring
      rw [hite, sum_ite_eq']
      simp
    have hsplit : ∑ z : BitString m, ψ z * (signVal (orFun m z) + 1) =
        (∑ z : BitString m, ψ z * signVal (orFun m z)) + ∑ z : BitString m, ψ z := by
      simp_rw [mul_add, mul_one, sum_add_distrib]
    linarith
  have hsqrt_le : Real.sqrt ((m : ℝ) / 6) ≤ (d : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d, ?_⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    have : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
    linarith
  refine ⟨ψ, hnorm, hfour, fun S hS => hfour S ?_, hψ0⟩
  have hSlt : (#S : ℝ) < (d : ℝ) := hS.trans_le hsqrt_le
  exact_mod_cast hSlt

/-! ### General Fourier-cancellation and `L¹`-expectation lemmas -/

/-- Character of an embedded coordinate set equals the character on the original coordinates. -/
private theorem chi_comp_emb {α : Type*} {m : ℕ} (e : Fin m ↪ α)
    (S : Finset (Fin m)) (x : α → Bool) :
    chi ℝ S (fun j => x (e j)) = chi ℝ (S.map e) x := by
  simp [chi, prod_map]

/-- **General Fourier-cancellation lemma** (used for Theorem 3.6, Claim 5.3, Theorem 1.1, and
Theorem 6.1): if `fourierCoeff ψ S = 0` for all `|S| < d`, and some index `u₀` has fewer than `d`
coordinates in common with `⋃_{u ≠ u₀} range(ι u)`, then
`𝔼 x, ∏ u, ψ (x ∘ ι u) = 0`. -/
theorem expect_prod_comp_eq_zero_of_unique_coords {U α : Type*} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α] {m d : ℕ} (ι : U → Fin m ↪ α) {ψ : BitString m → ℝ}
    (hψ : ∀ S : Finset (Fin m), #S < d → fourierCoeff ψ S = 0)
    (u₀ : U)
    (hshared : #((univ.map (ι u₀)) ∩
      ((univ.erase u₀).biUnion fun u => univ.map (ι u))) < d) :
    𝔼 x : α → Bool, ∏ u : U, ψ (fun j => x (ι u j)) = 0 := by
  classical
  have hexpand (x : α → Bool) :
      ∏ u : U, ψ (fun j => x (ι u j)) =
        ∑ T : U → Finset (Fin m),
          (∏ u : U, fourierCoeff ψ (T u)) * ∏ u : U, chi ℝ ((T u).map (ι u)) x := by
    have hfac (u : U) : ψ (fun j => x (ι u j)) =
        ∑ S : Finset (Fin m), fourierCoeff ψ S * chi ℝ (S.map (ι u)) x := by
      rw [← sum_fourierCoeff_mul_chi ψ (fun j => x (ι u j))]
      exact sum_congr rfl fun S _ => by rw [chi_comp_emb]
    simp_rw [hfac, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [hexpand]
  rw [Finset.expect_sum_comm]
  refine sum_eq_zero fun T _ => ?_
  rw [← Finset.mul_expect]
  by_cases hTu₀ : #(T u₀) < d
  · have h0 : ∏ u : U, fourierCoeff ψ (T u) = 0 :=
      prod_eq_zero (mem_univ u₀) (hψ (T u₀) hTu₀)
    rw [h0, zero_mul]
  · push Not at hTu₀
    -- Since `#((T u₀).map (ι u₀)) ≥ d` while fewer than `d` coordinates of `ι u₀` appear in any
    -- other `ι u`, some `a ∈ (T u₀).map (ι u₀)` is disjoint from every `(T u).map (ι u)` (`u ≠
    -- u₀`).
    set shared := (univ.map (ι u₀)) ∩ ((univ.erase u₀).biUnion fun u => univ.map (ι u))
    have hnot_sub : ¬((T u₀).map (ι u₀) ⊆ shared) := by
      intro hsub
      have hle := card_le_card hsub
      rw [card_map] at hle
      omega
    obtain ⟨a, ha_mem, ha_not_shared⟩ := Finset.not_subset.mp hnot_sub
    have ha_not_other (u : U) (hu : u ≠ u₀) : a ∉ (T u).map (ι u) := by
      intro ha_u
      apply ha_not_shared
      refine mem_inter.mpr ⟨?_, mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩, ?_⟩⟩
      · obtain ⟨j, _, rfl⟩ := mem_map.mp ha_mem
        exact mem_map_of_mem _ (mem_univ j)
      · obtain ⟨j, _, rfl⟩ := mem_map.mp ha_u
        exact mem_map_of_mem _ (mem_univ j)
    -- Flipping bit `a` negates the product of characters, so its uniform expectation vanishes.
    let flip : (α → Bool) ≃ (α → Bool) :=
      { toFun := fun x => Function.update x a (!x a)
        invFun := fun x => Function.update x a (!x a)
        left_inv := fun x => by
          funext i; by_cases hi : i = a <;> simp [hi]
        right_inv := fun x => by
          funext i; by_cases hi : i = a <;> simp [hi] }
    have hflip (x : α → Bool) :
        ∏ u : U, chi ℝ ((T u).map (ι u)) (flip x) =
          -(∏ u : U, chi ℝ ((T u).map (ι u)) x) := by
      rw [← mul_prod_erase univ _ (mem_univ u₀), ← mul_prod_erase univ _ (mem_univ u₀)]
      have h1 : chi ℝ ((T u₀).map (ι u₀)) (Function.update x a (!x a)) =
          -chi ℝ ((T u₀).map (ι u₀)) x := by
        rw [chi_update_of_mem ha_mem, ← mul_one (-chi ℝ ((T u₀).map (ι u₀)) x)]
        have horig : chi ℝ ((T u₀).map (ι u₀)) x =
            (-1 : ℝ) ^ (x a).toNat * chi ℝ (((T u₀).map (ι u₀)).erase a) x := by
          have := chi_update_of_mem (R := ℝ) ha_mem x (x a)
          rwa [Function.update_eq_self] at this
        rw [horig]
        cases x a <;> norm_num
      have h2 : ∏ u ∈ univ.erase u₀, chi ℝ ((T u).map (ι u)) (Function.update x a (!x a)) =
          ∏ u ∈ univ.erase u₀, chi ℝ ((T u).map (ι u)) x :=
        prod_congr rfl fun u hu => chi_update_of_notMem (ha_not_other u (mem_erase.mp hu).1) x _
      change chi ℝ ((T u₀).map (ι u₀)) (Function.update x a (!x a)) *
          ∏ u ∈ univ.erase u₀, chi ℝ ((T u).map (ι u)) (Function.update x a (!x a)) = _
      rw [h1, h2, neg_mul]
    have hexp_zero : 𝔼 x : α → Bool, ∏ u : U, chi ℝ ((T u).map (ι u)) x = 0 := by
      have hshift := Fintype.expect_equiv flip
        (fun x : α → Bool => ∏ u : U, chi ℝ ((T u).map (ι u)) (flip x))
        (fun x : α → Bool => ∏ u : U, chi ℝ ((T u).map (ι u)) x)
        (fun _ => rfl)
      have hneg : 𝔼 x : α → Bool, ∏ u : U, chi ℝ ((T u).map (ι u)) (flip x) =
          -(𝔼 x : α → Bool, ∏ u : U, chi ℝ ((T u).map (ι u)) x) := by
        simp_rw [hflip, Finset.expect_neg_distrib]
      linarith
    rw [hexp_zero, mul_zero]

/-- **General `L¹`-expectation bound** (Claim 5.4 in general form): for any `ψ : {0, 1}^m → ℝ`
with `∑ |ψ| = 1` and any coordinate maps `ι : U → Fin m → α`,
`|𝔼 x, ∏ u, ψ (x ∘ ι u)| ≤ 2 ^ (-|⋃ u, range(ι u)|)`. -/
theorem abs_expect_prod_comp_le_two_pow_neg_card_union {U α : Type*} [Fintype U]
    [Fintype α] [DecidableEq α] {m : ℕ} (ι : U → Fin m → α) {ψ : BitString m → ℝ}
    (hψ : ∑ z : BitString m, |ψ z| = 1) :
    |𝔼 x : α → Bool, ∏ u : U, ψ (fun j => x (ι u j))| ≤
      (2 : ℝ) ^ (-(#(univ.biUnion fun u => univ.image (ι u)) : ℤ)) := by
  classical
  obtain ⟨h, μ, hdecomp, hμ, _⟩ := exists_sign_pmf_of_sum_abs_eq_one hψ
  -- Product distribution `μ^{⊗ U}` on `U × Fin m → Bool`.
  have hprod_sum : ∑ f : U × Fin m → Bool, ∏ u : U, μ (fun j => f (u, j)) = 1 := by
    let e : (U × Fin m → Bool) ≃ (U → BitString m) := Equiv.curry U (Fin m) Bool
    have hrew : (∑ f : U × Fin m → Bool, ∏ u : U, μ (fun j => f (u, j))) =
        ∑ g : U → BitString m, ∏ u : U, μ (g u) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hrew, ← Fintype.prod_sum]
    exact prod_eq_one fun _ _ => (tsum_fintype (f := fun z => μ z)).symm.trans μ.tsum_coe
  let μProd : PMF (U × Fin m → Bool) := PMF.ofFintype (fun f => ∏ u : U, μ (fun j => f (u, j)))
    hprod_sum
  have hμProd_toReal (f : U × Fin m → Bool) :
      (μProd f).toReal = ∏ u : U, (μ (fun j => f (u, j))).toReal := by
    simp [μProd, ENNReal.toReal_prod]
  let idx : U × Fin m → α := fun p => ι p.1 p.2
  have himage : univ.image idx = univ.biUnion fun u => univ.image (ι u) := by
    ext a
    simp [idx]
  have hbound : ∑ x : α → Bool, (μProd (fun p => x (idx p))).toReal ≤
      (2 : ℝ) ^ (Fintype.card α - #(univ.biUnion fun u => univ.image (ι u))) := by
    simpa [himage] using sum_pmf_comp_le_two_pow_sub_card μProd idx
  have hcard_le : #(univ.biUnion fun u => univ.image (ι u)) ≤ Fintype.card α :=
    card_le_univ _
  calc |𝔼 x : α → Bool, ∏ u : U, ψ (fun j => x (ι u j))|
      ≤ 𝔼 x : α → Bool, |∏ u : U, ψ (fun j => x (ι u j))| := abs_expect_le _ _
    _ = (∑ x : α → Bool, (μProd (fun p => x (idx p))).toReal) / (2 : ℝ) ^ Fintype.card α := by
        rw [Fintype.expect_eq_sum_div_card]
        simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.abs_prod, hμProd_toReal]
        exact prod_congr rfl fun u _ => by rw [hμ]
    _ ≤ (2 : ℝ) ^ (Fintype.card α - #(univ.biUnion fun u => univ.image (ι u))) /
          (2 : ℝ) ^ Fintype.card α :=
        div_le_div_of_nonneg_right hbound (by positivity)
    _ = (2 : ℝ) ^ (-(#(univ.biUnion fun u => univ.image (ι u)) : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ), ← zpow_natCast (2 : ℝ), ← zpow_sub₀ two_ne_zero]
        congr 1
        omega

/-! ### Elementary binomial / exponential estimates -/

/-- Elementary Stirling upper bound: `choose M i ≤ (e * M / i) ^ i` for `1 ≤ i`. -/
theorem choose_le_exp_mul_div_pow (M : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (M.choose i : ℝ) ≤ (Real.exp 1 * (M : ℝ) / (i : ℝ)) ^ i := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := by positivity
  have hexp : (i : ℝ) ^ i / (i.factorial : ℝ) ≤ (Real.exp 1) ^ i := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg i) (i + 1)
    have hterm : (i : ℝ) ^ i / (i.factorial : ℝ) ≤
        ∑ k ∈ range (i + 1), (i : ℝ) ^ k / (k.factorial : ℝ) :=
      single_le_sum (f := fun k => (i : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self i))
    calc (i : ℝ) ^ i / (i.factorial : ℝ)
        ≤ Real.exp (i : ℝ) := hterm.trans hsum
      _ = (Real.exp 1) ^ i := by rw [← Real.exp_nat_mul, mul_one]
  have hchoose_fac : (M.choose i : ℝ) * (i.factorial : ℝ) ≤ (M : ℝ) ^ i := by
    have hnat : M.choose i * i.factorial ≤ M ^ i := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow M i
    exact_mod_cast hnat
  have h1 : (M.choose i : ℝ) ≤ (M : ℝ) ^ i / (i.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hchoose_fac
  have h2 : (M : ℝ) ^ i / (i.factorial : ℝ) ≤ (M : ℝ) ^ i * (Real.exp 1) ^ i / (i : ℝ) ^ i := by
    rw [le_div_iff₀ (pow_pos hi_pos i), div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
    have h3 : (i : ℝ) ^ i ≤ (Real.exp 1) ^ i * (i.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ i := by positivity
    nlinarith
  calc (M.choose i : ℝ)
      ≤ (M : ℝ) ^ i * (Real.exp 1) ^ i / (i : ℝ) ^ i := h1.trans h2
    _ = (Real.exp 1 * (M : ℝ) / (i : ℝ)) ^ i := by rw [div_pow, mul_pow]; ring

/-! ### Two-party pattern matrices (Theorems 3.6 and 3.7) -/

/-- The two-party pattern matrix `F(x, V) = f(x|_V)` for `x ∈ {0, 1}^N` and `V ∈ binom([N], n)`. -/
@[expose] def patternMatrixFun {n : ℕ} (f : BitString n → Bool) (N : ℕ) :
    BitString N → SizedSubset N n → Bool :=
  fun x V => f (restrictSubset x V)

/-- The lifted pattern matrix probability distribution
`P(x, V) = 2 ^ (-N + n) * binom(N, n)⁻¹ * μ(x|_V)`. -/
noncomputable def patternMatrixDist {n N : ℕ} (μ : PMF (BitString n)) (hN : n ≤ N) :
    PMF (BitString N × SizedSubset N n) := by
  have hchoose_pos : 0 < N.choose n := Nat.choose_pos hN
  have hsum : ∑ q : BitString N × SizedSubset N n,
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ *
        (μ (restrictSubset q.1 q.2)).toReal) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    have hreal : ∑ q : BitString N × SizedSubset N n,
        (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ *
          (μ (restrictSubset q.1 q.2)).toReal = 1 := by
      rw [Fintype.sum_prod_type_right]
      have hinner (V : SizedSubset N n) :
          ∑ x : BitString N,
              (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ *
                (μ (restrictSubset x V)).toReal = (N.choose n : ℝ)⁻¹ := by
        rw [← Finset.mul_sum, sum_restrictSubset V (fun z => (μ z).toReal),
          Cslib.Probability.PMF.sum_toReal μ, mul_one]
        have hpow : (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (2 : ℝ) ^ (N - n) = 1 := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
          have : -(N : ℤ) + (n : ℤ) + ((N - n : ℕ) : ℤ) = 0 := by omega
          rw [this, zpow_zero]
        calc (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ * (2 : ℝ) ^ (N - n)
            = ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (2 : ℝ) ^ (N - n)) * (N.choose n : ℝ)⁻¹ := by ring
          _ = (N.choose n : ℝ)⁻¹ := by rw [hpow, one_mul]
      simp_rw [hinner]
      rw [sum_const, card_univ, card_sizedSubset, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hchoose_pos.ne')]
    rw [hreal, ENNReal.ofReal_one]
  exact PMF.ofFintype _ hsum

/-- Pointwise probability mass of `patternMatrixDist` as a real number. -/
theorem patternMatrixDist_toReal {n N : ℕ} (μ : PMF (BitString n)) (hN : n ≤ N)
    (x : BitString N) (V : SizedSubset N n) :
    (patternMatrixDist μ hN (x, V)).toReal =
      (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ * (μ (restrictSubset x V)).toReal := by
  unfold patternMatrixDist
  rw [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Hypergeometric intersection count for a fixed `n`-subset `V` of `Fin N`: the number of
`n`-subsets `W` with `|V ∩ W| = i` is `n.choose i * (N - n).choose (n - i)`. -/
private theorem card_sizedSubset_inter_eq {n N : ℕ} (V : SizedSubset N n) (i : ℕ) :
    #{W : SizedSubset N n | #(V.1 ∩ W.1) = i} ≤ n.choose i * (N - n).choose (n - i) := by
  classical
  let sA : Finset (Finset (Fin N)) := powersetCard i V.1
  let sB : Finset (Finset (Fin N)) := powersetCard (n - i) V.1ᶜ
  have hcard : #(sA ×ˢ sB) = n.choose i * (N - n).choose (n - i) := by
    rw [card_product, card_powersetCard, card_powersetCard, V.2, card_compl, Fintype.card_fin, V.2]
  rw [← hcard]
  have hsub : (univ.filter fun W : SizedSubset N n => #(V.1 ∩ W.1) = i).image
      (fun W => (V.1 ∩ W.1, W.1 \ V.1)) ⊆ sA ×ˢ sB := by
    intro p hp
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hp
    have hi : #(V.1 ∩ W.1) = i := (mem_filter.mp hW).2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, hi⟩,
      mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro a ha
      exact mem_compl.mpr (mem_sdiff.mp ha).2
    · have hsdiff : #(W.1 \ V.1) + #(V.1 ∩ W.1) = #W.1 := by
        rw [inter_comm]; exact card_sdiff_add_card_inter W.1 V.1
      rw [W.2, hi] at hsdiff
      dsimp only
      omega
  have hinj : Set.InjOn (fun W : SizedSubset N n => (V.1 ∩ W.1, W.1 \ V.1))
      (univ.filter fun W : SizedSubset N n => #(V.1 ∩ W.1) = i) := by
    intro W₁ _ W₂ _ heq
    have h1 : V.1 ∩ W₁.1 = V.1 ∩ W₂.1 := congrArg Prod.fst heq
    have h2 : W₁.1 \ V.1 = W₂.1 \ V.1 := congrArg Prod.snd heq
    apply Subtype.ext
    have hrec (S : Finset (Fin N)) : (V.1 ∩ S) ∪ (S \ V.1) = S := by
      ext a; by_cases ha : a ∈ V.1 <;> simp [ha]
    rw [← hrec W₁.1, ← hrec W₂.1, h1, h2]
  rw [← card_image_of_injOn hinj]
  exact card_le_card hsub

/-- Hypergeometric upper bound: `(N - n).choose (n - i) / N.choose n ≤ (n / N) ^ i`
for `i ≤ n ≤ N`. -/
private theorem choose_sub_div_choose_le_pow {n N i : ℕ} (hi : i ≤ n) (hN : n ≤ N) :
    ((N - n).choose (n - i) : ℝ) / (N.choose n : ℝ) ≤ ((n : ℝ) / (N : ℝ)) ^ i := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hn0 : n = 0 := by omega
    have hi0 : i = 0 := by omega
    simp [hn0, hi0]
  have h1 : (N - n).choose (n - i) ≤ (N - i).choose (n - i) :=
    Nat.choose_le_choose (n - i) (by omega)
  have hdesc_id : ∀ j ≤ n, (N - j).choose (n - j) * N.descFactorial j =
      N.choose n * n.descFactorial j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1' := Nat.choose_succ_right_eq (N - j) (n - j - 1)
      have h2' : n - j = (n - j - 1) + 1 := by omega
      have h3' : N - j - (n - j - 1) = N - n + 1 := by omega
      have hstep : (N - j).choose (n - j) * (n - j) =
          (N - j - 1).choose (n - j - 1) * (N - j) := by
        have := Nat.add_one_mul_choose_eq (N - j - 1) (n - j - 1)
        have hNj : N - j - 1 + 1 = N - j := by omega
        rw [hNj, ← h2'] at this
        linarith
      have hstep2 : (N - (j + 1)).choose (n - (j + 1)) * (N - j) =
          (N - j).choose (n - j) * (n - j) := by
        have hNj1 : N - (j + 1) = N - j - 1 := by omega
        have hnj1 : n - (j + 1) = n - j - 1 := by omega
        rw [hNj1, hnj1]
        exact hstep.symm
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      calc (N - (j + 1)).choose (n - (j + 1)) * ((N - j) * N.descFactorial j)
          = ((N - (j + 1)).choose (n - (j + 1)) * (N - j)) * N.descFactorial j := by ring
        _ = (N - j).choose (n - j) * (n - j) * N.descFactorial j := by rw [hstep2]
        _ = (n - j) * ((N - j).choose (n - j) * N.descFactorial j) := by ring
        _ = (n - j) * (N.choose n * n.descFactorial j) := by rw [ih (by omega)]
        _ = N.choose n * ((n - j) * n.descFactorial j) := by ring
  have hratio : ((n.descFactorial i : ℝ)) / (N.descFactorial i : ℝ) ≤ ((n : ℝ) / (N : ℝ)) ^ i := by
    have hdesc_le : ∀ j ≤ n,
        (n.descFactorial j : ℝ) * (N : ℝ) ^ j ≤ (N.descFactorial j : ℝ) * (n : ℝ) ^ j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        push_cast
        have hstep : ((n - j : ℕ) : ℝ) * (N : ℝ) ≤ ((N - j : ℕ) : ℝ) * (n : ℝ) := by
          have hjN : j ≤ N := by omega
          have hsub1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hsub2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN
          rw [hsub1, hsub2]
          have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hih := ih (by omega)
        have hNn : (0 : ℝ) ≤ (N - j : ℕ) := Nat.cast_nonneg _
        have hNdesc : (0 : ℝ) ≤ (N.descFactorial j : ℝ) := Nat.cast_nonneg _
        have hnj : (0 : ℝ) ≤ (n - j : ℕ) := Nat.cast_nonneg _
        have hnpow : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
        calc ((n - j : ℕ) : ℝ) * (n.descFactorial j : ℝ) * ((N : ℝ) ^ j * (N : ℝ))
            = (((n - j : ℕ) : ℝ) * (N : ℝ)) * ((n.descFactorial j : ℝ) * (N : ℝ) ^ j) := by ring
          _ ≤ (((N - j : ℕ) : ℝ) * (n : ℝ)) * ((N.descFactorial j : ℝ) * (n : ℝ) ^ j) :=
              mul_le_mul hstep hih (by positivity) (by positivity)
          _ = ((N - j : ℕ) : ℝ) * (N.descFactorial j : ℝ) * ((n : ℝ) ^ j * (n : ℝ)) := by ring
    have hNdesc_pos : (0 : ℝ) < (N.descFactorial i : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    rw [div_pow, div_le_div_iff₀ hNdesc_pos (by positivity), mul_comm ((n : ℝ) ^ i)]
    exact hdesc_le i hi
  have hchoose_pos : (0 : ℝ) < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hN
  have hNdesc_pos : (0 : ℝ) < (N.descFactorial i : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hreal_id : ((N - i).choose (n - i) : ℝ) / (N.choose n : ℝ) =
      (n.descFactorial i : ℝ) / (N.descFactorial i : ℝ) := by
    rw [div_eq_div_iff hchoose_pos.ne' hNdesc_pos.ne', mul_comm (n.descFactorial i : ℝ)]
    exact_mod_cast hdesc_id i hi
  calc ((N - n).choose (n - i) : ℝ) / (N.choose n : ℝ)
      ≤ ((N - i).choose (n - i) : ℝ) / (N.choose n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1) hchoose_pos.le
    _ = (n.descFactorial i : ℝ) / (N.descFactorial i : ℝ) := hreal_id
    _ ≤ ((n : ℝ) / (N : ℝ)) ^ i := hratio

/-- **Theorem 3.6** (`paper.md:205-221`): if `h : {0, 1}^n → Bool` and `μ` is a probability
distribution on `{0, 1}^n` with `fourierCoeff (fun z => signVal (h z) * μ z) S = 0` for all
`|S| < d` (`d ≥ 1`), and `n ≤ N`, then for the two-party pattern matrix `H` and distribution `P`,
`disc_P(H) ≤ (4 * e * n^2 / (N * d)) ^ (d / 2)`. -/
theorem theorem_3_6 {n N d : ℕ} (hd : 1 ≤ d) (hN : n ≤ N)
    (h : BitString n → Bool) (μ : PMF (BitString n))
    (hfour : ∀ S : Finset (Fin n), #S < d →
      fourierCoeff (fun z => signVal (h z) * (μ z).toReal) S = 0) :
    Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ≤
      (4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))) ^ ((d : ℝ) / 2) := by
  classical
  -- Edge case: if `4 e n² / (N d) ≥ 1`, the bound is ≥ 1 ≥ disc.
  have hdisc_le_one : Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ≤
    1 := by
    obtain ⟨A, B, hAB⟩ := Communication.exists_abs_sum_eq_discrepancy
      (patternMatrixDist μ hN) (patternMatrixFun h N)
    rw [← hAB]
    calc |∑ x ∈ A, ∑ V ∈ B, (patternMatrixDist μ hN (x, V)).toReal *
            signVal (patternMatrixFun h N x V)|
        ≤ ∑ x ∈ A, ∑ V ∈ B, |(patternMatrixDist μ hN (x, V)).toReal *
            signVal (patternMatrixFun h N x V)| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ = ∑ x ∈ A, ∑ V ∈ B, (patternMatrixDist μ hN (x, V)).toReal :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
            rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ x, ∑ V, (patternMatrixDist μ hN (x, V)).toReal :=
          (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => ENNReal.toReal_nonneg).trans
            (sum_le_sum fun _ _ => sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg)
      _ = 1 := by rw [← Fintype.sum_prod_type']; exact Cslib.Probability.PMF.sum_toReal _
  by_cases hbase : 1 ≤ 4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))
  · exact hdisc_le_one.trans (Real.one_le_rpow hbase (by positivity))
  push Not at hbase
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn0' : n = 0 := by omega
    subst hn0'
    have h0 := hfour ∅ (by simp; omega)
    rw [fourierCoeff_eq_sum] at h0
    have htot := Cslib.Probability.PMF.sum_toReal μ
    rw [Fintype.sum_unique] at htot
    rw [Fintype.sum_unique, htot, mul_one, chi_empty, mul_one,
      Fintype.card_fin, pow_zero, div_one] at h0
    simp only [signVal] at h0
    split_ifs at h0 <;> norm_num at h0
  have hN_pos : 0 < N := lt_of_lt_of_le hn_pos hN
  set ψ : BitString n → ℝ := fun z => signVal (h z) * (μ z).toReal
  have hψ_norm : ∑ z : BitString n, |ψ z| = 1 := by
    calc ∑ z : BitString n, |ψ z|
        = ∑ z : BitString n, (μ z).toReal := sum_congr rfl fun z _ => by
            simp [ψ, abs_mul, abs_signVal, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = 1 := Cslib.Probability.PMF.sum_toReal μ
  -- Step 1: Cauchy–Schwarz reduces `disc_P(H)^2` to `2^(2n) * 𝔼_{V,W} |𝔼_x [ψ(x|_V) ψ(x|_W)]|`.
  have hsq_le : Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ^ 2 ≤
      (2 : ℝ) ^ (2 * n) * 𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
        |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| := by
    obtain ⟨A, B, hAB⟩ := Communication.exists_abs_sum_eq_discrepancy
      (patternMatrixDist μ hN) (patternMatrixFun h N)
    set cP : ℝ := (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹
    have hcP0 : 0 ≤ cP := by positivity
    have hdisc_le_sum :
        Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ≤
          cP * ∑ x : BitString N, |∑ V ∈ B, ψ (restrictSubset x V)| := by
      rw [← hAB]
      have hfactor : ∑ x ∈ A, ∑ V ∈ B,
            (patternMatrixDist μ hN (x, V)).toReal * signVal (patternMatrixFun h N x V) =
          cP * ∑ x ∈ A, ∑ V ∈ B, ψ (restrictSubset x V) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun V _ => ?_
        rw [patternMatrixDist_toReal]
        simp only [cP, ψ, patternMatrixFun]
        ring
      rw [hfactor, abs_mul, abs_of_nonneg hcP0]
      refine mul_le_mul_of_nonneg_left ?_ hcP0
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    have hcs : (∑ x : BitString N, |∑ V ∈ B, ψ (restrictSubset x V)|) ^ 2 ≤
        (2 : ℝ) ^ N * ∑ x : BitString N, (∑ V ∈ B, ψ (restrictSubset x V)) ^ 2 := by
      let g : BitString N → ℝ := fun x => |∑ V ∈ B, ψ (restrictSubset x V)|
      have h0 : 0 ≤ ∑ x : BitString N, ∑ y : BitString N, (g x - g y) ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x : BitString N, ∑ y : BitString N, (g x - g y) ^ 2 =
          2 * ((2 : ℝ) ^ N * ∑ x : BitString N, g x ^ 2 - (∑ x : BitString N, g x) ^ 2) := by
        have h1 (x : BitString N) : ∑ y : BitString N, (g x - g y) ^ 2 =
            (2 : ℝ) ^ N * g x ^ 2 - 2 * g x * (∑ y, g y) + ∑ y, g y ^ 2 := by
          simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, card_bitString,
            nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, card_bitString,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        push_cast; ring
      have hsq : ∑ x : BitString N, g x ^ 2 =
          ∑ x : BitString N, (∑ V ∈ B, ψ (restrictSubset x V)) ^ 2 :=
        sum_congr rfl fun x _ => sq_abs _
      rw [hsq] at hexp
      linarith
    have hexpand : ∑ x : BitString N, (∑ V ∈ B, ψ (restrictSubset x V)) ^ 2 ≤
        (2 : ℝ) ^ N * (N.choose n : ℝ) ^ 2 *
          𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
            |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| := by
      have hrew : ∑ x : BitString N, (∑ V ∈ B, ψ (restrictSubset x V)) ^ 2 =
          ∑ V ∈ B, ∑ W ∈ B, ∑ x : BitString N,
            ψ (restrictSubset x V) * ψ (restrictSubset x W) := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun V _ => ?_
        rw [sum_comm]
      rw [hrew]
      have hle_abs : ∑ V ∈ B, ∑ W ∈ B, ∑ x : BitString N,
            ψ (restrictSubset x V) * ψ (restrictSubset x W) ≤
          ∑ V : SizedSubset N n, ∑ W : SizedSubset N n,
            |∑ x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| := by
        calc _ ≤ ∑ V ∈ B, ∑ W ∈ B,
              |∑ x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _
          _ ≤ ∑ V : SizedSubset N n, ∑ W : SizedSubset N n,
              |∑ x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| :=
            (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => abs_nonneg _).trans
              (sum_le_sum fun _ _ => sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
      refine hle_abs.trans_eq ?_
      have hinner (V W : SizedSubset N n) :
          |∑ x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| =
            (2 : ℝ) ^ N *
              |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| := by
        rw [Fintype.expect_eq_sum_div_card, card_bitString, Nat.cast_pow, Nat.cast_ofNat,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N),
          mul_div_cancel₀ _ (by positivity)]
      simp_rw [hinner, ← Finset.mul_sum]
      rw [Fintype.expect_eq_sum_div_card, card_sizedSubset]
      simp_rw [Fintype.expect_eq_sum_div_card, card_sizedSubset, ← sum_div]
      have hc0 : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hN).ne'
      field_simp [hc0]
    have hcancel : cP ^ 2 * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * (N.choose n : ℝ) ^ 2)) =
        (2 : ℝ) ^ (2 * n) := by
      have hc0 : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hN).ne'
      have hpow : (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (2 : ℝ) ^ N = (2 : ℝ) ^ n := by
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
        simp
      calc cP ^ 2 * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * (N.choose n : ℝ) ^ 2))
          = ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (2 : ℝ) ^ N) ^ 2 *
            ((N.choose n : ℝ)⁻¹ * (N.choose n : ℝ)) ^ 2 := by simp only [cP]; ring
        _ = ((2 : ℝ) ^ n) ^ 2 * 1 ^ 2 := by rw [hpow, inv_mul_cancel₀ hc0]
        _ = (2 : ℝ) ^ (2 * n) := by rw [one_pow, mul_one, ← pow_mul, mul_comm]
    calc Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ^ 2
        ≤ (cP * ∑ x : BitString N, |∑ V ∈ B, ψ (restrictSubset x V)|) ^ 2 :=
          pow_le_pow_left₀ Communication.discrepancy_nonneg hdisc_le_sum 2
      _ = cP ^ 2 * (∑ x : BitString N, |∑ V ∈ B, ψ (restrictSubset x V)|) ^ 2 := mul_pow _ _ 2
      _ ≤ cP ^ 2 * ((2 : ℝ) ^ N * ∑ x : BitString N, (∑ V ∈ B, ψ (restrictSubset x V)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ cP ^ 2 * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * (N.choose n : ℝ) ^ 2 *
            𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
              |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)|)) := by
          gcongr
      _ = (cP ^ 2 * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * (N.choose n : ℝ) ^ 2))) *
            𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
              |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| := by ring
      _ = (2 : ℝ) ^ (2 * n) * 𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
            |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| := by
          rw [hcancel]
  -- Step 2: Bound the inner expectation for each pair `(V, W)` by `0` if `|V ∩ W| < d` and
  -- `2 ^ (-(2n - |V ∩ W|))` otherwise.
  have hpair (V W : SizedSubset N n) :
      (2 : ℝ) ^ (2 * n) * |𝔼 x : BitString N, ψ (restrictSubset x V) * ψ (restrictSubset x W)| ≤
        if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0 := by
    let ι2 : Fin 2 → Fin n ↪ Fin N := fun u =>
      if u = 0 then (V.1.orderEmbOfFin V.2).toEmbedding else (W.1.orderEmbOfFin W.2).toEmbedding
    have hprod_eq (x : BitString N) :
        ψ (restrictSubset x V) * ψ (restrictSubset x W) =
          ∏ u : Fin 2, ψ (fun j => x (ι2 u j)) := by
      rw [Fin.prod_univ_two]; rfl
    have hrange0 : univ.map (ι2 0) = V.1 := by
      ext a; simp only [ι2, ite_true, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem V.1 V.2 j,
        fun ha => by
          have hmem : a ∈ Set.range (V.1.orderEmbOfFin V.2) := by
            rw [Finset.range_orderEmbOfFin]; exact ha
          exact hmem⟩
    have hrange1 : univ.map (ι2 1) = W.1 := by
      ext a; simp only [ι2, one_ne_zero, ite_false, mem_map, mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem W.1 W.2 j,
        fun ha => by
          have hmem : a ∈ Set.range (W.1.orderEmbOfFin W.2) := by
            rw [Finset.range_orderEmbOfFin]; exact ha
          exact hmem⟩
    split_ifs with hinter
    · have hclaim := abs_expect_prod_comp_le_two_pow_neg_card_union (fun u j => ι2 u j) hψ_norm
      simp_rw [hprod_eq]
      have hunion : (univ.biUnion fun u : Fin 2 => univ.image (fun j => ι2 u j)) = V.1 ∪ W.1 := by
        ext a
        simp only [mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_two]
        rw [← map_eq_image, ← map_eq_image, hrange0, hrange1]
      rw [hunion] at hclaim
      have hcard_union : #(V.1 ∪ W.1) + #(V.1 ∩ W.1) = 2 * n := by
        have := card_union_add_card_inter V.1 W.1
        rw [V.2, W.2] at this; omega
      calc (2 : ℝ) ^ (2 * n) * |𝔼 x : BitString N, ∏ u : Fin 2, ψ (fun j => x (ι2 u j))|
          ≤ (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (-(#(V.1 ∪ W.1) : ℤ)) :=
            mul_le_mul_of_nonneg_left hclaim (by positivity)
        _ = (2 : ℝ) ^ #(V.1 ∩ W.1) := by
            rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ)]
            congr 1; omega
    · push Not at hinter
      have hshared : #(univ.map (ι2 0) ∩
          ((univ.erase (0 : Fin 2)).biUnion fun u => univ.map (ι2 u))) < d := by
        have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
        rw [herase, Finset.singleton_biUnion, hrange0, hrange1]
        exact hinter
      have h0 := expect_prod_comp_eq_zero_of_unique_coords ι2 hfour 0 hshared
      simp_rw [hprod_eq]
      rw [h0, abs_zero, mul_zero]
  -- Step 3: Sum over intersection sizes `i = d, ..., n` and apply the hypergeometric bound.
  have hsum_bound :
      Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ^ 2 ≤
        (4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))) ^ d := by
    have hr_lt : 2 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ)) < 1 / 2 := by
      have h2x : 4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ)) =
          2 * (2 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))) := by ring
      linarith
    set r : ℝ := 2 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))
    have hr_nonneg : 0 ≤ r := by positivity
    have hV_bound (V : SizedSubset N n) :
        𝔼 W : SizedSubset N n, (if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0) ≤
          (2 * r) ^ d := by
      have hfib : 𝔼 W : SizedSubset N n,
            (if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0) =
          ∑ i ∈ Icc d n,
            (2 : ℝ) ^ i * ((#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) / (N.choose n : ℝ)) := by
        rw [Fintype.expect_eq_sum_div_card, card_sizedSubset,
          ← Finset.sum_fiberwise_of_maps_to (g := fun W : SizedSubset N n => #(V.1 ∩ W.1))
            (t := range (n + 1))
            (fun W _ => mem_range.mpr
              (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq V.2)))]
        rw [sum_div]
        have hsplit : ∑ i ∈ range (n + 1),
              (∑ W ∈ univ.filter (fun W : SizedSubset N n => #(V.1 ∩ W.1) = i),
                if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0) / (N.choose n : ℝ) =
            ∑ i ∈ (range (n + 1)).filter (fun i => d ≤ i),
              (2 : ℝ) ^ i * ((#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) /
                (N.choose n : ℝ)) := by
          rw [sum_filter]
          refine sum_congr rfl fun i _ => ?_
          by_cases hdi : d ≤ i
          · simp only [hdi, ↓reduceIte]
            have hcongr : ∑ W ∈ univ.filter (fun W : SizedSubset N n => #(V.1 ∩ W.1) = i),
                (if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0) =
                (#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) * (2 : ℝ) ^ i := by
              calc ∑ W ∈ univ.filter (fun W : SizedSubset N n => #(V.1 ∩ W.1) = i),
                    (if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0)
                  = ∑ _W ∈ univ.filter (fun W : SizedSubset N n => #(V.1 ∩ W.1) = i),
                    (2 : ℝ) ^ i := sum_congr rfl fun W hW => by simp [(mem_filter.mp hW).2, hdi]
                _ = (#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) * (2 : ℝ) ^ i := by
                    rw [sum_const, nsmul_eq_mul]
            rw [hcongr]; ring
          · simp only [hdi, ↓reduceIte]
            have hzero : ∑ W ∈ univ.filter (fun W : SizedSubset N n => #(V.1 ∩ W.1) = i),
                (if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0) = 0 :=
              sum_eq_zero fun W hW => by rw [(mem_filter.mp hW).2]; simp [hdi]
            rw [hzero, zero_div]
        have hIcc : (range (n + 1)).filter (fun i => d ≤ i) = Icc d n := by
          ext i; simp [and_comm]
        rw [hsplit, hIcc]
      rw [hfib]
      have hterm_le (i : ℕ) (hi : i ∈ Icc d n) :
          (2 : ℝ) ^ i * ((#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) / (N.choose n : ℝ)) ≤
            r ^ i := by
        obtain ⟨hdi, hin⟩ := mem_Icc.mp hi
        have hi1 : 1 ≤ i := hd.trans hdi
        have hcard := card_sizedSubset_inter_eq V i
        have hhyp := choose_sub_div_choose_le_pow hin hN
        have hcho := choose_le_exp_mul_div_pow n hi1
        have hprob : (#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) / (N.choose n : ℝ) ≤
            (n.choose i : ℝ) * ((n : ℝ) / (N : ℝ)) ^ i := by
          calc (#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) / (N.choose n : ℝ)
              ≤ ((n.choose i : ℝ) * ((N - n).choose (n - i) : ℝ)) / (N.choose n : ℝ) := by
                gcongr; exact_mod_cast hcard
            _ = (n.choose i : ℝ) * (((N - n).choose (n - i) : ℝ) / (N.choose n : ℝ)) :=
                mul_div_assoc _ _ _
            _ ≤ (n.choose i : ℝ) * ((n : ℝ) / (N : ℝ)) ^ i :=
                mul_le_mul_of_nonneg_left hhyp (Nat.cast_nonneg _)
        have hri : 2 * (Real.exp 1 * (n : ℝ) / (i : ℝ)) * ((n : ℝ) / (N : ℝ)) ≤ r := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
          have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          have hd_le_i : (d : ℝ) ≤ (i : ℝ) := by exact_mod_cast hdi
          simp only [r]
          rw [show 2 * (Real.exp 1 * (n : ℝ) / (i : ℝ)) * ((n : ℝ) / (N : ℝ)) =
            2 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (i : ℝ)) by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hd_le_i hN_pos'.le)
        calc (2 : ℝ) ^ i * ((#{W : SizedSubset N n | #(V.1 ∩ W.1) = i} : ℝ) / (N.choose n : ℝ))
            ≤ (2 : ℝ) ^ i * ((n.choose i : ℝ) * ((n : ℝ) / (N : ℝ)) ^ i) :=
              mul_le_mul_of_nonneg_left hprob (by positivity)
          _ ≤ (2 : ℝ) ^ i * ((Real.exp 1 * (n : ℝ) / (i : ℝ)) ^ i * ((n : ℝ) / (N : ℝ)) ^ i) := by
              gcongr
          _ = (2 * (Real.exp 1 * (n : ℝ) / (i : ℝ)) * ((n : ℝ) / (N : ℝ))) ^ i := by
              rw [mul_pow, mul_pow]; ring
          _ ≤ r ^ i := pow_le_pow_left₀ (by positivity) hri i
      have hgeom : ∑ i ∈ Icc d n, r ^ i ≤ 2 * r ^ d := by
        by_cases hdn : d ≤ n
        · have hshift : ∑ i ∈ Icc d n, r ^ i = r ^ d * ∑ j ∈ range (n - d + 1), r ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij' (fun i => i - d) (fun j => j + d) ?_ ?_ ?_ ?_ ?_
            · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
            · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
            · intro i hi; simp only [mem_Icc] at hi; omega
            · intro j _; omega
            · intro i hi; simp only [mem_Icc] at hi
              rw [← pow_add, add_tsub_cancel_of_le hi.1]
          rw [hshift]
          have hgeo_le : ∑ j ∈ range (n - d + 1), r ^ j ≤ 2 := by
            have h1 := geom_sum_eq (by linarith : r ≠ 1) (n - d + 1)
            rw [h1]
            have hnum : r ^ (n - d + 1) - 1 ≥ -1 := by linarith [pow_nonneg hr_nonneg (n - d + 1)]
            have hden : r - 1 ≤ -(1 / 2 : ℝ) := by linarith
            rw [div_le_iff_of_neg (by linarith)]
            linarith
          nlinarith [pow_nonneg hr_nonneg d]
        · have hempty : Icc d n = ∅ := Icc_eq_empty hdn
          rw [hempty, sum_empty]
          positivity
      have h2d : 2 * r ^ d ≤ (2 * r) ^ d := by
        rw [mul_pow]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two hd
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hr_nonneg d)
      exact (sum_le_sum hterm_le).trans (hgeom.trans h2d)
    calc Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) ^ 2
        ≤ 𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
            ((2 : ℝ) ^ (2 * n) * |𝔼 x : BitString N,
              ψ (restrictSubset x V) * ψ (restrictSubset x W)|) := by
          simpa only [← Finset.mul_expect] using hsq_le
      _ ≤ 𝔼 V : SizedSubset N n, 𝔼 W : SizedSubset N n,
            (if d ≤ #(V.1 ∩ W.1) then (2 : ℝ) ^ #(V.1 ∩ W.1) else 0) :=
          Finset.expect_le_expect fun V _ => Finset.expect_le_expect fun W _ => hpair V W
      _ ≤ 𝔼 _V : SizedSubset N n, (2 * r) ^ d := Finset.expect_le_expect fun V _ => hV_bound V
      _ = (2 * r) ^ d := by
          have : Nonempty (SizedSubset N n) :=
            let ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (n := n)
              (s := (univ : Finset (Fin N))) (by simpa using hN)
            ⟨⟨S, hS⟩⟩
          exact Finset.expect_const univ_nonempty _
      _ = (4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))) ^ d := by
          congr 1; simp only [r]; ring
  -- Take square roots on both sides.
  have hdisc0 : 0 ≤ Communication.discrepancy (patternMatrixDist μ hN) (patternMatrixFun h N) :=
    Communication.discrepancy_nonneg
  have hrhs0 : 0 ≤ 4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ)) := by positivity
  have hrpow_sq : ((4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))) ^ ((d : ℝ) / 2)) ^ 2 =
      (4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ))) ^ d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrhs0]
    norm_num
  nlinarith [Real.rpow_nonneg hrhs0 ((d : ℝ) / 2)]

/-- **Theorem 3.7** (`paper.md:224-262`): for any Boolean function `f : {0, 1}^n → Bool` with
`d = deg_{1/3}(f) ≥ 1`, and `N ≥ 16 e n² / d`, the two-party pattern matrix
`F(x, V) = f(x|_V)` satisfies
`(1 / 86) * d * log₂(N d / (4 e n²)) ≤ R_{1/3}(F)`. -/
theorem theorem_3_7 {n N : ℕ} (f : BitString n → Bool)
    (hd : 1 ≤ approxDegreeSign (1 / 3) (fun z => signVal (f z)))
    (hN_bound : 16 * Real.exp 1 * (n : ℝ) ^ 2 /
        (approxDegreeSign (1 / 3) (fun z => signVal (f z)) : ℝ) ≤ (N : ℝ))
    {c : ℕ} (hc : Communication.PublicCoin.ecomplexityFun (1 / 3) (patternMatrixFun f N) ≤ c) :
    (1 / 86 : ℝ) * (approxDegreeSign (1 / 3) (fun z => signVal (f z)) : ℝ) *
        Real.logb 2 ((N : ℝ) * (approxDegreeSign (1 / 3) (fun z => signVal (f z)) : ℝ) /
          (4 * Real.exp 1 * (n : ℝ) ^ 2)) ≤ (c : ℝ) := by
  classical
  set d := approxDegreeSign (1 / 3) (fun z => signVal (f z))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_le_n : d ≤ n := by
    refine approxDegreeSign_le_of_mem_lowDegree (p :=
      fun z => signVal (f z)) ?_ (fun x => by norm_num)
    simpa [Fintype.card_fin] using mem_lowDegree_self (fun z => signVal (f z))
  have hn_pos : 1 ≤ n := hd.trans hd_le_n
  have hN_ge_n : n ≤ N := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (n : ℝ) ≤ 16 * Real.exp 1 * (n : ℝ) ^ 2 / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hd_le_n' : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    exact_mod_cast h1.trans hN_bound
  -- Step 1: Dual polynomial from Fact 3.5.
  obtain ⟨ψ, hfour, hnorm, hcorr⟩ := fact_3_5 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (fun z => signVal (f z)) hd
  obtain ⟨h, μ, hdecomp, _, _⟩ := exists_sign_pmf_of_sum_abs_eq_one hnorm
  have hfour' : ∀ S : Finset (Fin n), #S < d →
      fourierCoeff (fun z => signVal (h z) * (μ z).toReal) S = 0 := by
    intro S hS
    have heq : (fun z => signVal (h z) * (μ z).toReal) = ψ := funext fun z => (hdecomp z).symm
    rw [heq]; exact hfour S hS
  -- Step 2: Discrepancy bound from Theorem 3.6 and correlation `(3.5)`.
  set P := patternMatrixDist μ hN_ge_n
  set F := patternMatrixFun f N
  set H := patternMatrixFun h N
  have hdisc := theorem_3_6 hd hN_ge_n h μ hfour'
  have hcorr_F : (1 / 3 : ℝ) <
      innerProd (fun q : BitString N × SizedSubset N n => signVal (F q.1 q.2))
        (hadamard (fun q : BitString N × SizedSubset N n => signVal (H q.1 q.2)) (pmfReal P)) := by
    have hsum_eq :
        innerProd (fun q : BitString N × SizedSubset N n => signVal (F q.1 q.2))
          (hadamard (fun q : BitString N × SizedSubset N n => signVal (H q.1 q.2)) (pmfReal P)) =
        ∑ z : BitString n, ψ z * signVal (f z) := by
      simp only [innerProd_eq_sum, hadamard_apply, pmfReal_apply, P, F, H, patternMatrixFun]
      rw [Fintype.sum_prod_type_right]
      simp_rw [patternMatrixDist_toReal]
      have hinner (V : SizedSubset N n) :
          ∑ x : BitString N, signVal (f (restrictSubset x V)) *
              (signVal (h (restrictSubset x V)) *
                ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ *
                  (μ (restrictSubset x V)).toReal)) =
            (N.choose n : ℝ)⁻¹ * ∑ z : BitString n, ψ z * signVal (f z) := by
        have hrew : ∑ x : BitString N, signVal (f (restrictSubset x V)) *
              (signVal (h (restrictSubset x V)) *
                ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ *
                  (μ (restrictSubset x V)).toReal)) =
            ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹) *
              ∑ x : BitString N, ψ (restrictSubset x V) * signVal (f (restrictSubset x V)) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun x _ => by rw [hdecomp]; ring
        rw [hrew, sum_restrictSubset V (fun z => ψ z * signVal (f z))]
        have hpow : (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (2 : ℝ) ^ (N - n) = 1 := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
          have : -(N : ℤ) + (n : ℤ) + ((N - n : ℕ) : ℤ) = 0 := by omega
          rw [this, zpow_zero]
        calc (2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (N.choose n : ℝ)⁻¹ *
              ((2 : ℝ) ^ (N - n) * ∑ z, ψ z * signVal (f z))
            = ((2 : ℝ) ^ (-(N : ℤ) + (n : ℤ)) * (2 : ℝ) ^ (N - n)) *
              ((N.choose n : ℝ)⁻¹ * ∑ z, ψ z * signVal (f z)) := by ring
          _ = (N.choose n : ℝ)⁻¹ * ∑ z, ψ z * signVal (f z) := by rw [hpow, one_mul]
      simp_rw [hinner]
      rw [sum_const, card_univ, card_sizedSubset, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hN_ge_n).ne'), one_mul]
    rw [hsum_eq]; exact hcorr
  -- Step 3: Amplify `R_{1/3}(F)` to `R_{1/10}(F) ≤ 40 * c` (`(8/9)^20 < 1/10`), then apply Thm 3.3.
  have hamp : Communication.PublicCoin.ecomplexityFun (1 / 10) F ≤ 40 * c := by
    have h89 : (8 / 9 : ℝ) ^ 20 ≤ 1 / 10 := by norm_num
    have h1 : Communication.PublicCoin.ecomplexityFun (1 / 10) F ≤
        Communication.PublicCoin.ecomplexityFun ((8 / 9 : ℝ) ^ 20) F :=
      Communication.PublicCoin.ecomplexity_anti h89
    have h2 := Communication.PublicCoin.ecomplexityFun_le_two_mul_mul_one_third (f := F) 20
    have h3 : (2 : ℕ∞) * (20 : ℕ∞) * Communication.PublicCoin.ecomplexityFun (1 / 3) F ≤
        (40 : ℕ∞) * (c : ℕ∞) := by
      have h40 : (2 : ℕ∞) * (20 : ℕ∞) = 40 := by norm_num
      rw [h40]
      exact mul_le_mul_right hc 40
    exact h1.trans (h2.trans h3)
  have h33 := theorem_3_3_mul F H P hamp
  -- Step 4: Note `c ≥ 1` because `d ≥ 1` forces `f` (hence `F`) to be non-constant.
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    rw [hc0'] at hc
    obtain ⟨μp, hμp, hdep⟩ := Communication.PublicCoin.ecomplexity_le_iff.mp hc
    have hconst : ∀ z₁ z₂ : BitString n, f z₁ = f z₂ := by
      intro z₁ z₂
      obtain ⟨V⟩ : Nonempty (SizedSubset N n) :=
        let ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (n := n) (s := (univ : Finset (Fin N)))
          (by simpa using hN_ge_n)
        ⟨⟨S, hS⟩⟩
      have hsurj (z : BitString n) : ∃ x : BitString N, restrictSubset x V = z := by
        have hcard : #{x : BitString N | restrictSubset x V = z} = 2 ^ (N - n) :=
          card_filter_restrictSubset_eq V z
        have hpos : 0 < #{x : BitString N | restrictSubset x V = z} := by
          rw [hcard]; exact Nat.two_pow_pos _
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        exact ⟨x, (mem_filter.mp hx).2⟩
      obtain ⟨x₁, hx₁⟩ := hsurj z₁
      obtain ⟨x₂, hx₂⟩ := hsurj z₂
      have hrun_eq (p : Communication.Protocol (BitString N) (SizedSubset N n) Bool)
          (hp : p ∈ μp.support) : p.run x₁ V = p.run x₂ V := by
        have hd0 : p.depth = 0 := Nat.le_zero.mp (by exact_mod_cast
          (Communication.PublicCoin.depth_le_depth hp).trans hdep)
        cases p with
        | output _ => rfl
        | alice _ _ _ => simp at hd0
        | bob _ _ _ => simp at hd0
      by_contra hne
      have herr1 := hμp x₁ trivial V trivial
      have herr2 := hμp x₂ trivial V trivial
      have hsum1 : μp.errorProb (fun x V b => F x V = b) x₁ V +
          μp.errorProb (fun x V b => F x V = b) x₂ V = 1 := by
        simp only [Communication.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb]
        have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μp
          {p : Communication.Protocol (BitString N) (SizedSubset N n) Bool |
            F x₁ V = p.run x₁ V}
        have h2 : μp.toOuterMeasure {p | ¬F x₂ V = p.run x₂ V} =
            μp.toOuterMeasure {p | F x₁ V = p.run x₁ V} := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun p => ?_
          by_cases hp : p ∈ μp.support
          · have hrun := hrun_eq p hp
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, F, patternMatrixFun, hx₁, hx₂, hrun]
            cases hz₁ : f z₁ <;> cases hz₂ : f z₂
            · exact absurd (hz₁.trans hz₂.symm) hne
            · exact if_congr (by cases p.run x₂ V <;> decide) rfl rfl
            · exact if_congr (by cases p.run x₂ V <;> decide) rfl rfl
            · exact absurd (hz₁.trans hz₂.symm) hne
          · have hp0 : μp p = 0 := (PMF.apply_eq_zero_iff μp p).mpr hp
            simp [Set.indicator_apply, hp0]
        rw [h2, add_comm]
        simpa [Set.compl_ofPred] using hcompl
      linarith
    have hdeg0 : d ≤ 0 := by
      refine approxDegreeSign_le_of_mem_lowDegree (p := fun _ => signVal (f 0))
        (const_mem_lowDegree 0 _) fun z => ?_
      rw [hconst z 0]; simp
    omega
  -- Step 5: Combine `2/15 < 2^(40 c) * disc ≤ 2^(40 c) * R^(-d/2)` with `c ≥ 1`.
  set R : ℝ := (N : ℝ) * (d : ℝ) / (4 * Real.exp 1 * (n : ℝ) ^ 2)
  have hR_ge4 : 4 ≤ R := by
    simp only [R]
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ hd_pos).mp hN_bound
    linarith
  have hR_pos : 0 < R := by linarith
  have hdisc_R : Communication.discrepancy P H ≤ R ^ (-(d : ℝ) / 2) := by
    have hinv : 4 * Real.exp 1 * (n : ℝ) ^ 2 / ((N : ℝ) * (d : ℝ)) = R⁻¹ := by
      simp only [R, inv_div]
    rw [hinv, Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, ← neg_div] at hdisc
    exact hdisc
  have h215 : (1 / 8 : ℝ) < (2 : ℝ) ^ (40 * c) * R ^ (-(d : ℝ) / 2) := by
    have h1 : (2 / 15 : ℝ) < (2 : ℝ) ^ (40 * c) * Communication.discrepancy P H := by linarith
    have h2 : (2 : ℝ) ^ (40 * c) * Communication.discrepancy P H ≤
        (2 : ℝ) ^ (40 * c) * R ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hdisc_R (by positivity)
    linarith
  have hRpow : R ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ (40 * c + 3) := by
    have hmul : R ^ ((d : ℝ) / 2) * (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (40 * c) := by
      have hpos : 0 < R ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hR_pos _
      calc R ^ ((d : ℝ) / 2) * (1 / 8 : ℝ)
          ≤ R ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ (40 * c) * R ^ (-(d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left h215.le hpos.le
        _ = (2 : ℝ) ^ (40 * c) * (R ^ ((d : ℝ) / 2) * R ^ (-(d : ℝ) / 2)) := by ring
        _ = (2 : ℝ) ^ (40 * c) := by
            rw [← Real.rpow_add hR_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
              Real.rpow_zero, mul_one]
    rw [pow_add]
    norm_num at hmul ⊢
    linarith
  have hlog : ((d : ℝ) / 2) * Real.logb 2 R ≤ (40 * c + 3 : ℕ) := by
    calc ((d : ℝ) / 2) * Real.logb 2 R
        = Real.logb 2 (R ^ ((d : ℝ) / 2)) := (Real.logb_rpow_eq_mul_logb_of_pos hR_pos).symm
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (40 * c + 3)) :=
          Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hR_pos _) hRpow
      _ = ((40 * c + 3 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  push_cast at hlog
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  linarith

end Papers.toc_v006a010
