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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v006a010.Defs
public import Papers.toc_v006a010.Discrepancy
public import Papers.toc_v006a010.DualAndPattern
public import Papers.toc_v006a010.MultipartyPattern
public import Papers.toc_v006a010.SmallBiasGenerator
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Multiparty Discrepancy Bound (Derandomized Theorem 5.2)

This module defines the lifted dual function `explicitSepH` and probability distribution
`explicitSepDist` associated with the explicit generator in `SmallBiasGenerator.lean`, computes
the marginal joint probabilities (`jointProb_explicitSep`), and proves the derandomized
discrepancy bound `explicitSep_discrepancy_le`.

## Main definitions

* `Papers.«toc-v006a010».explicitSepH`: the lifted `(k₀ + 2)`-party function
  `H(x, s, y) = h(x|_{explicitCoord(s, y)})`.
* `Papers.«toc-v006a010».explicitSepDist`: the lifted `(k₀ + 2)`-party distribution
  `P(x, s, y) = 2 ^ (-(k₀ + 2) n + m) * μ(x|_{explicitCoord(s, y)})`.

## Main results

* `Papers.«toc-v006a010».jointProb_explicitSep`: marginal joint probabilities equal base `μ`-sums.
* `Papers.«toc-v006a010».explicitSep_discrepancy_le`: explicit multiparty discrepancy bound.
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF

/-! ### Explicit discrepancy bound for `explicitSepFn` -/

/-- The lifted `(k₀ + 2)`-party function `H(x, s, y) = h(x|_{explicitCoord(s, y)})`. -/
@[expose] def explicitSepH (k₀ : ℕ) {m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n) (h : BitString m → Bool) :
    (Fin (k₀ + 2) → BitString n) → Bool :=
  fun input =>
    h fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (input ⟨1, by omega⟩)
      (fun j => input ⟨j.val + 2, by omega⟩)) r)

/-- The lifted `(k₀ + 2)`-party probability distribution
`P(x, s, y) = 2 ^ (-(k₀ + 2) n + m) * μ(x|_{explicitCoord(s, y)})`. -/
noncomputable def explicitSepDist (k₀ : ℕ) {m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n)
    (μ : PMF (BitString m)) : PMF (Fin (k₀ + 2) → BitString n) := by
  classical
  let α : (Fin (k₀ + 1) → BitString n) → SizedSubset n m := fun sy =>
    let s := sy 0
    let y : Fin k₀ → BitString n := fun j => sy j.succ
    ⟨univ.map (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n s y)), by simp⟩
  let e : (Fin (k₀ + 2) → BitString n) ≃ BitString n × (Fin (k₀ + 1) → BitString n) :=
    Fin.consEquiv (fun _ : Fin (k₀ + 2) => BitString n) |>.symm
  let w : (Fin (k₀ + 2) → BitString n) → ℝ := fun input =>
    (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
      (μ fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (input ⟨1, by omega⟩)
        (fun j => input ⟨j.val + 2, by omega⟩)) r)).toReal
  have hm_le_n : m ≤ n := by
    have : m ≤ m * 2 ^ ℓ := Nat.le_mul_of_pos_right m (Nat.two_pow_pos ℓ)
    omega
  have hsum_real : ∑ input : Fin (k₀ + 2) → BitString n, w input = 1 := by
    have hrew : (∑ input : Fin (k₀ + 2) → BitString n, w input) =
        ∑ p : BitString n × (Fin (k₀ + 1) → BitString n),
          (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
            (μ fun r => p.1 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (p.2 0)
              (fun j => p.2 j.succ)) r)).toReal :=
      Fintype.sum_equiv e _ _ fun input => by
        simp only [w, e, Fin.consEquiv_symm_apply]
        have h1 : Fin.tail input 0 = input ⟨1, by omega⟩ := rfl
        have h2 : (fun j : Fin k₀ => Fin.tail input j.succ) =
            fun j : Fin k₀ => input ⟨j.val + 2, by omega⟩ := by
          funext j; exact congrArg input (Fin.ext (by simp))
        rw [h1, h2]
    rw [hrew, Fintype.sum_prod_type_right]
    have hinner (sy : Fin (k₀ + 1) → BitString n) :
        ∑ x : BitString n,
            (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
              (μ fun r => x (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (sy 0)
                (fun j => sy j.succ)) r)).toReal =
          (2 : ℝ) ^ (-((k₀ + 1) * n : ℤ)) := by
      rw [← Finset.mul_sum, sum_comp_emb (blockCoordEmb hfit _) (fun z => (μ z).toReal),
        Cslib.Probability.PMF.sum_toReal μ, mul_one, Fintype.card_fin, Fintype.card_fin,
        ← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
      congr 1
      push_cast [Nat.cast_sub hm_le_n]
      ring
    simp_rw [hinner]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_bitString, ← pow_mul,
      mul_comm n (k₀ + 1), nsmul_eq_mul]
    push_cast
    rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]
    simp
  have hsum_enn : ∑ input : Fin (k₀ + 2) → BitString n, ENNReal.ofReal (w input) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by dsimp only [w]; positivity), hsum_real,
      ENNReal.ofReal_one]
  exact PMF.ofFintype (fun input => ENNReal.ofReal (w input)) hsum_enn

/-- Pointwise probability mass of `explicitSepDist` as a real number. -/
theorem explicitSepDist_toReal {k₀ m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n) (μ : PMF (BitString m))
    (input : Fin (k₀ + 2) → BitString n) :
    (explicitSepDist k₀ hfit μ input).toReal =
      (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
        (μ fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (input ⟨1, by omega⟩)
          (fun j => input ⟨j.val + 2, by omega⟩)) r)).toReal := by
  unfold explicitSepDist
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Marginal joint probability under `explicitSepDist` equals the base probability under `μ`. -/
theorem jointProb_explicitSep {k₀ m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n) (μ : PMF (BitString m))
    (h : BitString m → Bool) (bf bh : Bool) :
    jointProb (explicitSepDist k₀ hfit μ) (explicitSepPos k₀ m ℓ n) (explicitSepH k₀ hfit h) bf bh =
      ∑ z ∈ univ.filter (fun z : BitString m => orFun m z = bf ∧ h z = bh), (μ z).toReal := by
  classical
  have hm_le_n : m ≤ n := by
    have : m ≤ m * 2 ^ ℓ := Nat.le_mul_of_pos_right m (Nat.two_pow_pos ℓ)
    omega
  have hpos_eq (input : Fin (k₀ + 2) → BitString n) :
      explicitSepPos k₀ m ℓ n input =
        orFun m fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n
          (input ⟨1, by omega⟩) (fun j => input ⟨j.val + 2, by omega⟩)) r) := by
    rw [explicitSepPos_apply]
    congr 1; funext r
    simp only [explicitCoord_eq, blockCoord_lt hfit _ r, ↓reduceDIte]
    exact congrArg (input 0) (Fin.ext (blockCoordEmb_val hfit _ r).symm)
  rw [jointProb_eq_sum]
  simp only [hpos_eq, explicitSepH, explicitSepDist_toReal]
  let e : (Fin (k₀ + 2) → BitString n) ≃ BitString n × (Fin (k₀ + 1) → BitString n) :=
    Fin.consEquiv (fun _ : Fin (k₀ + 2) => BitString n) |>.symm
  have hsum_eq :
      ∑ input ∈ univ.filter (fun input : Fin (k₀ + 2) → BitString n =>
          orFun m (fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n
            (input ⟨1, by omega⟩) (fun j => input ⟨j.val + 2, by omega⟩)) r)) = bf ∧
          h (fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n
            (input ⟨1, by omega⟩) (fun j => input ⟨j.val + 2, by omega⟩)) r)) = bh),
          (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
            (μ fun r => input 0 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n
              (input ⟨1, by omega⟩) (fun j => input ⟨j.val + 2, by omega⟩)) r)).toReal =
      ∑ p : BitString n × (Fin (k₀ + 1) → BitString n),
          (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
            (if orFun m (fun r => p.1 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (p.2 0)
                (fun j => p.2 j.succ)) r)) = bf ∧
              h (fun r => p.1 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (p.2 0)
                (fun j => p.2 j.succ)) r)) = bh then
              (μ fun r => p.1 (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (p.2 0)
                (fun j => p.2 j.succ)) r)).toReal else 0) := by
    rw [sum_filter]
    refine Fintype.sum_equiv e _ _ fun input => ?_
    have h1 : (e input).2 0 = input ⟨1, by omega⟩ := rfl
    have h2 : (fun j : Fin k₀ => (e input).2 j.succ) =
        fun j : Fin k₀ => input ⟨j.val + 2, by omega⟩ := by
      funext j; exact congrArg input (Fin.ext (by simp))
    have h0 : (e input).1 = input 0 := rfl
    rw [h0, h1, h2]
    split_ifs <;> ring
  rw [hsum_eq, Fintype.sum_prod_type_right]
  have hinner (sy : Fin (k₀ + 1) → BitString n) :
      ∑ x : BitString n,
          (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
            (if orFun m (fun r => x (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (sy 0)
                (fun j => sy j.succ)) r)) = bf ∧
              h (fun r => x (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (sy 0)
                (fun j => sy j.succ)) r)) = bh then
              (μ fun r => x (blockCoordEmb hfit (explicitBlockBits k₀ m ℓ n (sy 0)
                (fun j => sy j.succ)) r)).toReal else 0) =
        (2 : ℝ) ^ (-((k₀ + 1) * n : ℤ)) *
          ∑ z ∈ univ.filter (fun z : BitString m => orFun m z = bf ∧ h z = bh), (μ z).toReal := by
    rw [← Finset.mul_sum, sum_comp_emb (blockCoordEmb hfit _)
        (fun z => if orFun m z = bf ∧ h z = bh then (μ z).toReal else 0),
      Fintype.card_fin, Fintype.card_fin, ← sum_filter, ← mul_assoc, ← zpow_natCast (2 : ℝ),
      ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [Nat.cast_sub hm_le_n]
    ring
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_bitString, ← pow_mul,
    mul_comm n (k₀ + 1), nsmul_eq_mul, ← mul_assoc]
  have hcancel : (((2 ^ ((k₀ + 1) * n) : ℕ) : ℝ)) * (2 : ℝ) ^ (-((k₀ + 1) * n : ℤ)) = 1 := by
    push_cast; rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]; simp
  rw [hcancel, one_mul]

/-- **Explicit Discrepancy Bound** (derandomized Theorem 5.2 via David–Pitassi–Viola):
let `K = 2 ^ (k₀ + 1)`, `r = 2 ^ k₀ * (m * ℓ)`, `q = genFieldDeg k₀ m ℓ n`. Suppose `n ≥ 2`,
`m * 2 ^ ℓ ≤ n`, `1 ≤ d`, `16 * e * m * K ≤ 2 ^ ℓ`,
`k₀ * 2 ^ (m * K - m) * 2 ^ (-n) ≤ 2 ^ (-n / 4)`,
and `2 ^ (m * K) * √(2 ^ r) * (r * q) / 2 ^ (n / 2) ≤ 2 ^ (-n / 4)`. Then
`disc_P(H) ^ K ≤ 2 * 2 ^ (-n / 4) + 2 ^ (-d * K + 1)`. -/
theorem explicitSep_discrepancy_le {k₀ m ℓ n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hfit : m * 2 ^ ℓ ≤ n)
    (hblk : 16 * Real.exp 1 * (m : ℝ) * (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ ℓ)
    (hbad_bound : (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (m * 2 ^ (k₀ + 1) - m) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 4))
    (hprg_bound : (2 : ℝ) ^ (m * 2 ^ (k₀ + 1)) *
        Real.sqrt ((2 : ℝ) ^ (2 ^ k₀ * (m * ℓ))) *
        ((2 ^ k₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 4))
    (ψ : BitString m → ℝ) (h : BitString m → Bool) (μ : PMF (BitString m))
    (hψ_norm : ∑ z : BitString m, |ψ z| = 1)
    (hψ_eq : ∀ z, ψ z = signVal (h z) * (μ z).toReal)
    (hfour : ∀ S : Finset (Fin m), #S < d → fourierCoeff ψ S = 0) :
    NOF.discrepancy (explicitSepDist k₀ hfit μ)
        (explicitSepH k₀ hfit h) ^ (2 ^ (k₀ + 1)) ≤
      2 * (2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
  classical
  set K : ℕ := 2 ^ (k₀ + 1)
  set K₀ : ℕ := 2 ^ k₀
  have hK_eq : K = 2 * K₀ := by simp only [K, K₀, pow_succ']
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    have h0 := hfour ∅ (by simp; omega)
    rw [fourierCoeff_eq_sum, Fintype.sum_unique, chi_empty, mul_one,
      Fintype.card_fin, pow_zero, div_one] at h0
    rw [Fintype.sum_unique, h0, abs_zero] at hψ_norm
    norm_num at hψ_norm
  -- Step 1: Apply Theorem 3.1 (`last = 0`) and split the doubled coordinates into `(s0, s1)` and
  -- `(y0, y1)`.
  let combY (y0 y1 : Fin k₀ → BitString n) (z : BitString k₀) : Fin k₀ → BitString n :=
    fun j => if z j then y1 j else y0 j
  let Φ (w : Bool × BitString k₀ → BitString (m * ℓ)) : ℝ :=
    (2 : ℝ) ^ (m * K) *
      |𝔼 x : BitString n, ∏ u : Bool × BitString k₀, ψ (fun r => x (blockCoordEmb hfit (w u) r))|
  have hΦ_nonneg (w : Bool × BitString k₀ → BitString (m * ℓ)) : 0 ≤ Φ w := by
    dsimp only [Φ]; positivity
  have hΦ_le (w : Bool × BitString k₀ → BitString (m * ℓ)) :
      Φ w ≤ (2 : ℝ) ^ (m * K - m) := by
    have hL1 := abs_expect_prod_comp_le_two_pow_neg_card_union
      (fun u r => blockCoordEmb hfit (w u) r) hψ_norm
    have hcard_ge_m : m ≤ #(univ.biUnion fun u : Bool × BitString k₀ =>
        univ.image fun r : Fin m => blockCoordEmb hfit (w u) r) := by
      have h0 : (univ.image fun r : Fin m => blockCoordEmb hfit (w (false, (0 : BitString k₀))) r) ⊆
          univ.biUnion fun u : Bool × BitString k₀ =>
            univ.image fun r : Fin m => blockCoordEmb hfit (w u) r :=
        subset_biUnion_of_mem
          (fun u : Bool × BitString k₀ => univ.image fun r : Fin m => blockCoordEmb hfit (w u) r)
          (mem_univ (false, (0 : BitString k₀)))
      have hcard0 : #(univ.image fun r : Fin m =>
          blockCoordEmb hfit (w (false, (0 : BitString k₀))) r) = m := by
        rw [card_image_of_injective _ (blockCoordEmb hfit _).injective, card_univ, Fintype.card_fin]
      calc m = _ := hcard0.symm
        _ ≤ _ := card_le_card h0
    have hm_le : m ≤ m * K := Nat.le_mul_of_pos_right m (Nat.two_pow_pos _)
    calc Φ w ≤ (2 : ℝ) ^ (m * K) *
            (2 : ℝ) ^ (-(#(univ.biUnion fun u : Bool × BitString k₀ =>
              univ.image fun r : Fin m => blockCoordEmb hfit (w u) r) : ℤ)) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ ≤ (2 : ℝ) ^ (m * K) * (2 : ℝ) ^ (-(m : ℤ)) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity)
      _ = (2 : ℝ) ^ (m * K - m) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ)]
          congr 1; omega
  have hΦ_le_pow (w : Bool × BitString k₀ → BitString (m * ℓ)) :
      Φ w ≤ (2 : ℝ) ^ (m * K) :=
    (hΦ_le w).trans (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _))
  -- Reduce `disc ^ K` via Theorem 3.1 to `𝔼 y0, 𝔼 y1, 𝔼 s0, 𝔼 s1, Φ (fun (b, z) => gen (s^b,
  -- y^z))`.
  have hdisc_le :
      NOF.discrepancy (explicitSepDist k₀ hfit μ) (explicitSepH k₀ hfit h) ^ K ≤
        𝔼 p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n),
          𝔼 ss : BitString n × BitString n,
            Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
              (combY p.1 p.2 u.2) := by
    have h31 := theorem_3_1 (0 : Fin (k₀ + 2)) (explicitSepH k₀ hfit h) (explicitSepDist k₀ hfit μ)
    rw [Fintype.card_fin, show k₀ + 2 - 1 = k₀ + 1 from by omega] at h31
    have hcard_tot : (Fintype.card (Fin (k₀ + 2) → BitString n) : ℝ) =
        (2 : ℝ) ^ ((k₀ + 2) * n) := by
      rw [Fintype.card_fun, Fintype.card_fin, card_bitString, ← pow_mul, mul_comm]
      push_cast; rfl
    rw [hcard_tot, div_pow, div_le_iff₀ (by positivity)] at h31
    let emb2 : Fin k₀ ↪ Fin (k₀ + 2) :=
      ⟨fun j => ⟨j.val + 2, by omega⟩, fun j₁ j₂ h => Fin.ext (by
        have hval := congrArg Fin.val h; dsimp only at hval; omega)⟩
    have hemb2 (j : Fin k₀) : emb2 j = ⟨j.val + 2, by omega⟩ := rfl
    let ePow : (Bool × BitString k₀) ≃ ((univ : Finset (Fin (k₀ + 2))).erase 0).powerset :=
      { toFun := fun u =>
          ⟨(if u.1 then {(⟨1, by omega⟩ : Fin (k₀ + 2))} else ∅) ∪
              (univ.filter fun j : Fin k₀ => u.2 j = true).map emb2,
            mem_powerset.mpr fun a ha => by
              refine mem_erase.mpr ⟨?_, mem_univ a⟩
              rcases mem_union.mp ha with ha1 | ha2
              · split_ifs at ha1 with hu1
                · rw [mem_singleton.mp ha1]; intro h0; exact absurd (congrArg Fin.val h0) (by simp)
                · exact absurd ha1 (notMem_empty _)
              · obtain ⟨j, _, rfl⟩ := mem_map.mp ha2
                rw [hemb2]; intro h0; exact absurd (congrArg Fin.val h0) (by simp)⟩
        invFun := fun S => (decide ((⟨1, by omega⟩ : Fin (k₀ + 2)) ∈ S.1),
          fun j : Fin k₀ => decide (emb2 j ∈ S.1))
        left_inv := fun ⟨b, z⟩ => by
          refine Prod.ext ?_ ?_
          · cases b <;> simp [hemb2, Fin.ext_iff]
          · funext j
            by_cases hb : b = true <;> simp [hb, hemb2, Fin.ext_iff] <;> simp [← Fin.ext_iff]
        right_inv := fun S => by
          apply Subtype.ext
          ext a
          simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, decide_eq_true_eq]
          constructor
          · rintro (ha1 | ⟨j, hj, rfl⟩)
            · split_ifs at ha1 with h1
              · rw [mem_singleton.mp ha1]; exact h1
              · exact absurd ha1 (notMem_empty _)
            · exact hj
          · intro ha
            have ha0 : a ≠ 0 := (mem_erase.mp (mem_powerset.mp S.2 ha)).1
            have hval0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            by_cases hval1 : a.val = 1
            · left
              have ha1 : a = ⟨1, by omega⟩ := Fin.ext hval1
              rw [ha1] at ha ⊢
              simp only [ha, ↓reduceIte, mem_singleton]
            · right
              have hge2 : 2 ≤ a.val := by omega
              have heq : emb2 ⟨a.val - 2, by omega⟩ = a := by
                rw [hemb2]; exact Fin.ext (by dsimp only; omega)
              exact ⟨⟨a.val - 2, by omega⟩, heq.symm ▸ ha, heq⟩ }
    have hfactor (a b : Fin (k₀ + 2) → BitString n) :
        |𝔼 x : BitString n, ∏ S ∈ (univ.erase (0 : Fin (k₀ + 2))).powerset,
            (signVal (explicitSepH k₀ hfit h (Function.update (S.piecewise b a) 0 x)) *
              (explicitSepDist k₀ hfit μ (Function.update (S.piecewise b a) 0 x)).toReal)| *
          ((2 : ℝ) ^ ((k₀ + 2) * n)) ^ K =
        Φ fun u => explicitBlockBits k₀ m ℓ n
          (if u.1 then b ⟨1, by omega⟩ else a ⟨1, by omega⟩)
          (combY (fun j => a ⟨j.val + 2, by omega⟩) (fun j => b ⟨j.val + 2, by omega⟩) u.2) := by
      have hprod (x : BitString n) :
          ∏ S ∈ (univ.erase (0 : Fin (k₀ + 2))).powerset,
              (signVal (explicitSepH k₀ hfit h (Function.update (S.piecewise b a) 0 x)) *
                (explicitSepDist k₀ hfit μ (Function.update (S.piecewise b a) 0 x)).toReal) =
            ((2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ))) ^ K *
              ∏ u : Bool × BitString k₀,
                ψ fun r => x (blockCoordEmb hfit
                  (explicitBlockBits k₀ m ℓ n
                    (if u.1 then b ⟨1, by omega⟩ else a ⟨1, by omega⟩)
                    (combY (fun j => a ⟨j.val + 2, by omega⟩)
                      (fun j => b ⟨j.val + 2, by omega⟩) u.2)) r) := by
        rw [← Finset.prod_coe_sort, ← Fintype.prod_equiv ePow
          (fun u : Bool × BitString k₀ =>
            signVal (explicitSepH k₀ hfit h (Function.update ((ePow u).1.piecewise b a) 0 x)) *
              (explicitSepDist k₀ hfit μ (Function.update ((ePow u).1.piecewise b a) 0 x)).toReal)
          _ (fun _ => rfl)]
        have hterm (u : Bool × BitString k₀) :
            signVal (explicitSepH k₀ hfit h (Function.update ((ePow u).1.piecewise b a) 0 x)) *
                (explicitSepDist k₀ hfit μ
                  (Function.update ((ePow u).1.piecewise b a) 0 x)).toReal =
              (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) *
                ψ fun r => x (blockCoordEmb hfit
                  (explicitBlockBits k₀ m ℓ n
                    (if u.1 then b ⟨1, by omega⟩ else a ⟨1, by omega⟩)
                    (combY (fun j => a ⟨j.val + 2, by omega⟩)
                      (fun j => b ⟨j.val + 2, by omega⟩) u.2)) r) := by
          have hs_eq : Function.update ((ePow u).1.piecewise b a) 0 x ⟨1, by omega⟩ =
              if u.1 then b ⟨1, by omega⟩ else a ⟨1, by omega⟩ := by
            rw [Function.update_of_ne (by intro h0; exact absurd (congrArg Fin.val h0) (by simp))]
            cases hb : u.1
            · have hnot : (⟨1, by omega⟩ : Fin (k₀ + 2)) ∉ (ePow u).1 := by
                simp [ePow, hemb2, hb, Fin.ext_iff]
              rw [Finset.piecewise_eq_of_notMem _ _ _ hnot]; simp
            · have hmem : (⟨1, by omega⟩ : Fin (k₀ + 2)) ∈ (ePow u).1 := by simp [ePow, hb]
              rw [Finset.piecewise_eq_of_mem _ _ _ hmem]; simp
          have hy_eq : (fun j : Fin k₀ =>
              Function.update ((ePow u).1.piecewise b a) 0 x ⟨j.val + 2, by omega⟩) =
              combY (fun j => a ⟨j.val + 2, by omega⟩)
                (fun j => b ⟨j.val + 2, by omega⟩) u.2 := by
            funext j
            rw [Function.update_of_ne (by intro h0; exact absurd (congrArg Fin.val h0) (by simp))]
            by_cases hzj : u.2 j = true
            · have hmem : emb2 j ∈ (ePow u).1 := by
                simp only [ePow, Equiv.coe_fn_mk, mem_union, mem_map, mem_filter, mem_univ,
                  true_and]
                exact Or.inr ⟨j, hzj, rfl⟩
              change (ePow u).1.piecewise b a (emb2 j) = _
              rw [Finset.piecewise_eq_of_mem _ _ _ hmem, hemb2]; simp [combY, hzj]
            · have hnot : emb2 j ∉ (ePow u).1 := by
                simp only [ePow, Equiv.coe_fn_mk, mem_union, mem_map, mem_filter, mem_univ,
                  true_and, not_or]
                refine ⟨?_, ?_⟩
                · split_ifs <;> simp [hemb2, Fin.ext_iff]
                · rintro ⟨j', hj', hEq⟩
                  exact hzj (emb2.injective hEq ▸ hj')
              change (ePow u).1.piecewise b a (emb2 j) = _
              rw [Finset.piecewise_eq_of_notMem _ _ _ hnot, hemb2]; simp [combY, hzj]
          rw [explicitSepH, explicitSepDist_toReal, Function.update_self, hs_eq, hy_eq, hψ_eq]
          ring
        simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, Fintype.card_prod,
          Fintype.card_bool, card_bitString]
        congr 2; rw [hK_eq]
      have hpow_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ))) ^ K := by
        positivity
      simp_rw [hprod, ← Finset.mul_expect, abs_mul, abs_of_nonneg hpow_nonneg]
      rw [mul_right_comm, ← mul_pow]
      have hbase : (2 : ℝ) ^ (-((k₀ + 2) * n : ℤ) + (m : ℤ)) * (2 : ℝ) ^ ((k₀ + 2) * n) =
          (2 : ℝ) ^ m := by
        rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero]; simp
      rw [hbase, ← pow_mul]
    have heq :
        (𝔼 a : Fin (k₀ + 2) → BitString n, 𝔼 b : Fin (k₀ + 2) → BitString n,
          |𝔼 x : BitString n, ∏ S ∈ (univ.erase (0 : Fin (k₀ + 2))).powerset,
            (signVal (explicitSepH k₀ hfit h (Function.update (S.piecewise b a) 0 x)) *
              (explicitSepDist k₀ hfit μ (Function.update (S.piecewise b a) 0 x)).toReal)|) *
          ((2 : ℝ) ^ ((k₀ + 2) * n)) ^ K =
        𝔼 p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n),
          𝔼 ss : BitString n × BitString n,
            Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
              (combY p.1 p.2 u.2) := by
      rw [Finset.expect_mul]
      simp_rw [Finset.expect_mul, hfactor]
      let eSplit : (Fin (k₀ + 2) → BitString n) ≃
          BitString n × (BitString n × (Fin k₀ → BitString n)) :=
        { toFun := fun a => (a 0, (a ⟨1, by omega⟩, fun j => a ⟨j.val + 2, by omega⟩))
          invFun := fun q i =>
            if h0 : i.val = 0 then q.1
            else if h1 : i.val = 1 then q.2.1
            else q.2.2 ⟨i.val - 2, by omega⟩
          left_inv := fun a => by
            funext i
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceDIte]; exact congrArg a (Fin.ext h0.symm)
            · by_cases h1 : i.val = 1
              · simp only [h1, ↓reduceDIte]; exact congrArg a (Fin.ext h1.symm)
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg a (Fin.ext (by simp; omega))
          right_inv := fun ⟨x, s, y⟩ => by
            refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
            funext j; simp }
      rw [Fintype.expect_equiv eSplit
        (fun a => 𝔼 b : Fin (k₀ + 2) → BitString n,
          Φ fun u => explicitBlockBits k₀ m ℓ n
            (if u.1 then b ⟨1, by omega⟩ else a ⟨1, by omega⟩)
            (combY (fun j => a ⟨j.val + 2, by omega⟩) (fun j => b ⟨j.val + 2, by omega⟩) u.2))
        (fun q => 𝔼 b : Fin (k₀ + 2) → BitString n,
          Φ fun u => explicitBlockBits k₀ m ℓ n
            (if u.1 then b ⟨1, by omega⟩ else q.2.1)
            (combY q.2.2 (fun j => b ⟨j.val + 2, by omega⟩) u.2)) (fun _ => rfl)]
      rw [Fintype.expect_prod_type]
      dsimp only
      rw [Finset.expect_const univ_nonempty, Fintype.expect_prod_type]
      have hinner (s0 : BitString n) (y0 : Fin k₀ → BitString n) :
          (𝔼 b : Fin (k₀ + 2) → BitString n,
              Φ fun u => explicitBlockBits k₀ m ℓ n
                (if u.1 then b ⟨1, by omega⟩ else s0)
                (combY y0 (fun j => b ⟨j.val + 2, by omega⟩) u.2)) =
            𝔼 s1 : BitString n, 𝔼 y1 : Fin k₀ → BitString n,
              Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then s1 else s0) (combY y0 y1 u.2) := by
        rw [Fintype.expect_equiv eSplit
          (fun b => Φ fun u => explicitBlockBits k₀ m ℓ n
            (if u.1 then b ⟨1, by omega⟩ else s0)
            (combY y0 (fun j => b ⟨j.val + 2, by omega⟩) u.2))
          (fun q => Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then q.2.1 else s0)
            (combY y0 q.2.2 u.2)) (fun _ => rfl)]
        rw [Fintype.expect_prod_type]
        dsimp only
        rw [Finset.expect_const univ_nonempty, Fintype.expect_prod_type]
      simp_rw [hinner]
      rw [Fintype.expect_prod_type]
      simp_rw [Fintype.expect_prod_type]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun y0 _ => ?_
      have hswap :
          (𝔼 s0 : BitString n, 𝔼 s1 : BitString n, 𝔼 y1 : Fin k₀ → BitString n,
              Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then s1 else s0) (combY y0 y1 u.2)) =
            𝔼 s0 : BitString n, 𝔼 y1 : Fin k₀ → BitString n, 𝔼 s1 : BitString n,
              Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then s1 else s0) (combY y0 y1 u.2) :=
        Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
      rw [hswap, Finset.expect_comm]
    exact h31.trans_eq heq
  -- Step 2: Uniform bound `𝔼_{w ~ uniform} Φ(w) ≤ 2 ^ (-d * K + 1)` using `prob_blockUnion_eq_le`.
  have hunif_Φ_le :
      𝔼 w : Bool × BitString k₀ → BitString (m * ℓ), Φ w ≤
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
    let eK : (Bool × BitString k₀) ≃ Fin K :=
      (Fintype.equivFin (Bool × BitString k₀)).trans
        (finCongr (by simp [K, Fintype.card_prod, Fintype.card_bool, pow_succ']))
    let eBits : BitString (m * ℓ) ≃ (Fin m → Fin (2 ^ ℓ)) :=
      { toFun := fun bits r => BitString.equivFin ℓ fun t =>
          bits ⟨r.val * ℓ + t.val, by
            have : (r.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ r.isLt
            have : r.val * ℓ + ℓ = (r.val + 1) * ℓ := by ring
            omega⟩
        invFun := fun v idx =>
          if hℓ : 0 < ℓ then
            (BitString.equivFin ℓ).symm (v ⟨idx.val / ℓ, Nat.div_lt_of_lt_mul
              (mul_comm m ℓ ▸ idx.isLt)⟩) ⟨idx.val % ℓ, Nat.mod_lt _ hℓ⟩
          else false
        left_inv := fun bits => by
          funext idx
          rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
          · exact absurd idx.isLt (by simp)
          · simp only [hℓ, ↓reduceDIte]
            have hdiv_lt : idx.val / ℓ < m := Nat.div_lt_of_lt_mul (mul_comm m ℓ ▸ idx.isLt)
            have hq : idx.val / ℓ * ℓ + idx.val % ℓ = idx.val := by
              rw [mul_comm]; exact Nat.div_add_mod idx.val ℓ
            have h1 := congrFun ((BitString.equivFin ℓ).symm_apply_apply
              (fun t : Fin ℓ => bits ⟨idx.val / ℓ * ℓ + t.val, by
                have : (idx.val / ℓ + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hdiv_lt
                have : idx.val / ℓ * ℓ + ℓ = (idx.val / ℓ + 1) * ℓ := by ring
                omega⟩)) ⟨idx.val % ℓ, Nat.mod_lt _ hℓ⟩
            exact h1.trans (congrArg bits (Fin.ext hq))
        right_inv := fun v => by
          funext r
          rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
          · exact Fin.ext (by omega)
          · apply (BitString.equivFin ℓ).symm.injective
            rw [Equiv.symm_apply_apply]
            funext t
            have hlt : r.val * ℓ + t.val < m * ℓ := by
              have : (r.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ r.isLt
              have : r.val * ℓ + ℓ = (r.val + 1) * ℓ := by ring
              omega
            have hdiv : (r.val * ℓ + t.val) / ℓ = r.val := by
              rw [mul_comm r.val ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt t.isLt, add_zero]
            have hmod : (r.val * ℓ + t.val) % ℓ = t.val := by
              rw [mul_comm r.val ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
            simp [hℓ, hdiv, hmod] }
    let eAll : (Bool × BitString k₀ → BitString (m * ℓ)) ≃ (Fin K → Fin m → Fin (2 ^ ℓ)) :=
      Equiv.arrowCongr eK eBits
    set i₀ : ℕ := d * K₀
    have h2i₀ : 2 * i₀ = d * K := by rw [hK_eq]; ring
    have hi₀_pos : 1 ≤ i₀ := Nat.mul_pos hd (Nat.two_pow_pos k₀)
    have hcard_union_eq (w : Bool × BitString k₀ → BitString (m * ℓ)) :
        #(univ.biUnion fun u : Bool × BitString k₀ => univ.map (blockCoordEmb hfit (w u))) =
          #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, eAll w u r)) := by
      let fMap : Fin m × Fin (2 ^ ℓ) ↪ Fin n :=
        { toFun := fun p => ⟨p.1.val * 2 ^ ℓ + p.2.val, by
            have : (p.1.val + 1) * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ p.1.isLt
            have : p.1.val * 2 ^ ℓ + 2 ^ ℓ = (p.1.val + 1) * 2 ^ ℓ := by ring
            omega⟩
          inj' := fun p₁ p₂ h => by
            have hval := congrArg Fin.val h
            simp only at hval
            have hdiv1 : (p₁.1.val * 2 ^ ℓ + p₁.2.val) / 2 ^ ℓ = p₁.1.val := by
              rw [mul_comm p₁.1.val, Nat.mul_add_div (Nat.two_pow_pos ℓ),
                Nat.div_eq_of_lt p₁.2.isLt, add_zero]
            have hdiv2 : (p₂.1.val * 2 ^ ℓ + p₂.2.val) / 2 ^ ℓ = p₂.1.val := by
              rw [mul_comm p₂.1.val, Nat.mul_add_div (Nat.two_pow_pos ℓ),
                Nat.div_eq_of_lt p₂.2.isLt, add_zero]
            have h1 : p₁.1 = p₂.1 := Fin.ext (by rw [← hdiv1, hval, hdiv2])
            have h2 : p₁.2 = p₂.2 := Fin.ext (by
              rw [congrArg Fin.val h1] at hval; omega)
            exact Prod.ext h1 h2 }
      have hfMap (p : Fin m × Fin (2 ^ ℓ)) : (fMap p).val = p.1.val * 2 ^ ℓ + p.2.val := rfl
      have hblkEmb (bits : BitString (m * ℓ)) (r : Fin m) :
          (blockCoordEmb hfit bits r).val = blockCoord m ℓ bits r := rfl
      have hEq : (univ.biUnion fun u : Bool × BitString k₀ => univ.map (blockCoordEmb hfit (w u))) =
          (univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, eAll w u r)).map fMap := by
        ext a
        simp only [mem_biUnion, mem_univ, true_and, mem_map, mem_image]
        constructor
        · rintro ⟨u, r, rfl⟩
          refine ⟨(r, eAll w (eK u) r), ⟨eK u, r, rfl⟩, Fin.ext ?_⟩
          rw [hfMap, hblkEmb]
          simp only [blockCoord_eq, eAll, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.symm_apply_apply, eBits, Equiv.coe_fn_mk]
          congr 3
          funext t
          have hlt : r.val * ℓ + t.val < m * ℓ := by
            have : (r.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ r.isLt
            have : r.val * ℓ + ℓ = (r.val + 1) * ℓ := by ring
            omega
          simp [hlt]
        · rintro ⟨⟨r, c⟩, ⟨u, r', hEq⟩, rfl⟩
          have hr' : r' = r := congrArg Prod.fst hEq
          have hc : eAll w u r = c := hr' ▸ congrArg Prod.snd hEq
          subst hc
          refine ⟨eK.symm u, r, Fin.ext ?_⟩
          rw [hblkEmb, hfMap]
          simp only [blockCoord_eq, eAll, Equiv.arrowCongr_apply, Function.comp_apply, eBits,
            Equiv.coe_fn_mk]
          congr 3
          funext t
          have hlt : r.val * ℓ + t.val < m * ℓ := by
            have : (r.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ r.isLt
            have : r.val * ℓ + ℓ = (r.val + 1) * ℓ := by ring
            omega
          simp [hlt]
      rw [hEq, card_map]
    have hpt_w (w : Bool × BitString k₀ → BitString (m * ℓ)) :
        Φ w ≤ if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
            univ.image fun r : Fin m => (r, eAll w u r)) then
          (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
            univ.image fun r : Fin m => (r, eAll w u r))) else 0 := by
      set Ucard := #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, eAll w u r))
      have hU_le : Ucard ≤ m * K := by
        have := card_blockUnion_add_card_blockColl (eAll w); omega
      split_ifs with hi
      · have hL1 := abs_expect_prod_comp_le_two_pow_neg_card_union
          (fun u r => blockCoordEmb hfit (w u) r) hψ_norm
        have himg_eq : #(univ.biUnion fun u : Bool × BitString k₀ =>
            univ.image fun r : Fin m => blockCoordEmb hfit (w u) r) = Ucard := by
          have : (univ.biUnion fun u : Bool × BitString k₀ =>
              univ.image fun r : Fin m => blockCoordEmb hfit (w u) r) =
            univ.biUnion fun u : Bool × BitString k₀ => univ.map (blockCoordEmb hfit (w u)) := by
            ext a; simp
          rw [this, hcard_union_eq w]
        rw [himg_eq] at hL1
        calc Φ w ≤ (2 : ℝ) ^ (m * K) * (2 : ℝ) ^ (-(Ucard : ℤ)) :=
              mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = (2 : ℝ) ^ (m * K - Ucard) := by
              rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ)]
              congr 1; omega
      · push Not at hi
        have h0 := claim_5_3_general (U := Bool × BitString k₀)
          (fun u => blockCoordEmb hfit (w u)) hfour (by
            have hUeq : #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, eAll w u r)) = Ucard := rfl
            have hU_pos : 1 ≤ Ucard := by
              have hsub : (univ.image fun r : Fin m => (r, eAll w ⟨0, Nat.two_pow_pos _⟩ r)) ⊆
                  univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, eAll w u r) :=
                subset_biUnion_of_mem
                  (fun u : Fin K => univ.image fun r : Fin m => (r, eAll w u r)) (mem_univ _)
              have hc : #(univ.image fun r : Fin m => (r, eAll w ⟨0, Nat.two_pow_pos _⟩ r)) =
                m := by
                rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ,
                  Fintype.card_fin]
              have : m ≤ Ucard := hc ▸ card_le_card hsub
              omega
            rw [Fintype.card_prod, Fintype.card_bool, card_bitString, hcard_union_eq w, hUeq]
            have hcardK : 2 * 2 ^ k₀ = K := hK_eq.symm
            rw [hcardK, mul_assoc 2 m K, ← h2i₀]
            omega)
        dsimp only [Φ]; rw [h0, abs_zero, mul_zero]
    have hreidx :
        𝔼 w : Bool × BitString k₀ → BitString (m * ℓ),
            (if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, eAll w u r)) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, eAll w u r))) else 0) =
          𝔼 v : Fin K → Fin m → Fin (2 ^ ℓ),
            (if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, v u r)) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, v u r))) else 0) :=
      Fintype.expect_equiv eAll _ _ (fun _ => rfl)
    have hfib :
        𝔼 v : Fin K → Fin m → Fin (2 ^ ℓ),
            (if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, v u r)) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, v u r))) else 0) =
          ∑ i ∈ Icc i₀ (m * K),
            (2 : ℝ) ^ i *
              ((#{v : Fin K → Fin m → Fin (2 ^ ℓ) |
                  #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                    m * K - i} : ℝ) /
                (Fintype.card (Fin K → Fin m → Fin (2 ^ ℓ)) : ℝ)) := by
      rw [Fintype.expect_eq_sum_div_card,
        ← Finset.sum_fiberwise_of_maps_to
          (g := fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
            m * K - #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)))
          (t := range (m * K + 1)) (fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))),
        sum_div]
      have hfilt :
          ∑ i ∈ range (m * K + 1),
              (∑ v ∈ univ.filter (fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
                m * K - #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  i),
                if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                    univ.image fun r : Fin m => (r, v u r)) then
                  (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                    univ.image fun r : Fin m => (r, v u r))) else 0) /
                (Fintype.card (Fin K → Fin m → Fin (2 ^ ℓ)) : ℝ) =
            ∑ i ∈ (range (m * K + 1)).filter (fun i => i₀ ≤ i),
              (2 : ℝ) ^ i *
                ((#{v : Fin K → Fin m → Fin (2 ^ ℓ) |
                    #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                      m * K - i} : ℝ) /
                  (Fintype.card (Fin K → Fin m → Fin (2 ^ ℓ)) : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun i hi_r => ?_
        have hi_le : i ≤ m * K := Nat.lt_succ_iff.mp (mem_range.mp hi_r)
        by_cases hdi : i₀ ≤ i
        · simp only [hdi, ↓reduceIte]
          have hset_eq : (univ.filter fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
                m * K - #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  i) =
              univ.filter fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
                #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  m * K - i := by
            ext v
            simp only [mem_filter, mem_univ, true_and]
            have hle := card_blockUnion_add_card_blockColl v
            omega
          have hsum_c :
              (∑ v ∈ univ.filter (fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
                m * K - #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  i),
                if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                    univ.image fun r : Fin m => (r, v u r)) then
                  (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                    univ.image fun r : Fin m => (r, v u r))) else 0) =
              ∑ _v ∈ univ.filter (fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
                m * K - #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  i), (2 : ℝ) ^ i :=
            sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]; simp [hdi]
          rw [hsum_c, sum_const, hset_eq, nsmul_eq_mul]
          ring
        · simp only [hdi, ↓reduceIte]
          have h0 : ∑ v ∈ univ.filter (fun v : Fin K → Fin m → Fin (2 ^ ℓ) =>
              m * K - #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) = i),
              (if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                  univ.image fun r : Fin m => (r, v u r)) then
                (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                  univ.image fun r : Fin m => (r, v u r))) else 0) = 0 :=
            sum_eq_zero fun v hv => by rw [(mem_filter.mp hv).2]; simp [hdi]
          rw [h0, zero_div]
      have hIcc : (range (m * K + 1)).filter (fun i => i₀ ≤ i) = Icc i₀ (m * K) := by
        ext i; simp only [mem_filter, mem_range, mem_Icc]; omega
      rw [hfilt, hIcc]
    have hterm_le (i : ℕ) (hi : i ∈ Icc i₀ (m * K)) :
        (2 : ℝ) ^ i *
            ((#{v : Fin K → Fin m → Fin (2 ^ ℓ) |
                #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  m * K - i} : ℝ) /
              (Fintype.card (Fin K → Fin m → Fin (2 ^ ℓ)) : ℝ)) ≤
          (1 / 4 : ℝ) ^ i := by
      obtain ⟨hi_ge, hi_le⟩ := mem_Icc.mp hi
      have hi1 : 1 ≤ i := hi₀_pos.trans hi_ge
      have hprob := prob_blockUnion_eq_le (K := K) (m := m) (b := 2 ^ ℓ) (Nat.two_pow_pos ℓ) hi_le
      have hcho := choose_le_exp_mul_div_pow (m * K) hi1
      have hratio : 2 * (Real.exp 1 * (m * K : ℝ) / (i : ℝ)) * ((K : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
          1 / 4 := by
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
        have h2i_ge : (K : ℝ) ≤ 2 * (i : ℝ) := by
          have : K ≤ d * K := Nat.le_mul_of_pos_left K hd
          exact_mod_cast (by omega : K ≤ 2 * i)
        push_cast
        rw [show 2 * (Real.exp 1 * (m * K : ℝ) / (i : ℝ)) * ((K : ℝ) / (2 : ℝ) ^ ℓ) =
            (4 * Real.exp 1 * (m : ℝ) * (K : ℝ) ^ 2) / ((2 * (i : ℝ)) * (2 : ℝ) ^ ℓ) by ring,
          div_le_iff₀ (by positivity)]
        have hblk' : 16 * Real.exp 1 * (m : ℝ) * (K : ℝ) ≤ (2 : ℝ) ^ ℓ := by
          simpa [K] using hblk
        have hmul := mul_le_mul hblk' h2i_ge (Nat.cast_nonneg K) (by positivity)
        linarith
      calc (2 : ℝ) ^ i *
            ((#{v : Fin K → Fin m → Fin (2 ^ ℓ) |
                #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                  m * K - i} : ℝ) /
              (Fintype.card (Fin K → Fin m → Fin (2 ^ ℓ)) : ℝ))
          ≤ (2 : ℝ) ^ i * (((m * K).choose i : ℝ) * ((K : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ^ i) :=
            mul_le_mul_of_nonneg_left hprob (by positivity)
        _ ≤ (2 : ℝ) ^ i *
            ((Real.exp 1 * ((m * K : ℕ) : ℝ) / (i : ℝ)) ^ i * ((K : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ^ i)
              := by
            gcongr
        _ = (2 * (Real.exp 1 * (m * K : ℝ) / (i : ℝ)) * ((K : ℝ) / ((2 ^ ℓ : ℕ) : ℝ))) ^ i := by
            push_cast; rw [mul_pow, mul_pow]; ring
        _ ≤ (1 / 4 : ℝ) ^ i := pow_le_pow_left₀ (by positivity) hratio i
    have hgeom : ∑ i ∈ Icc i₀ (m * K), (1 / 4 : ℝ) ^ i ≤
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
      by_cases hle : i₀ ≤ m * K
      · have hshift : ∑ i ∈ Icc i₀ (m * K), (1 / 4 : ℝ) ^ i =
            (1 / 4 : ℝ) ^ i₀ * ∑ j ∈ range (m * K - i₀ + 1), (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun i => i - i₀) (fun j => j + i₀) ?_ ?_ ?_ ?_ ?_
          · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
          · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
          · intro i hi; simp only [mem_Icc] at hi; omega
          · intro _ _; omega
          · intro i hi; simp only [mem_Icc] at hi
            rw [← pow_add, add_tsub_cancel_of_le hi.1]
        rw [hshift]
        have hgeo : ∑ j ∈ range (m * K - i₀ + 1), (1 / 4 : ℝ) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have h0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (m * K - i₀ + 1) := by positivity
          have hrew : ((1 / 4 : ℝ) ^ (m * K - i₀ + 1) - 1) / (1 / 4 - 1) =
              (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m * K - i₀ + 1)) := by ring
          linarith
        have hpow_eq : (1 / 4 : ℝ) ^ i₀ * 2 = (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
          have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
          rw [h4, ← zpow_natCast ((2 : ℝ) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add_one₀ two_ne_zero]
          congr 1
          have h2i' : (2 * i₀ : ℤ) = (d * 2 ^ (k₀ + 1) : ℤ) := by exact_mod_cast h2i₀
          linarith
        exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq hpow_eq
      · rw [Icc_eq_empty hle, sum_empty]; positivity
    calc 𝔼 w : Bool × BitString k₀ → BitString (m * ℓ), Φ w
        ≤ 𝔼 w : Bool × BitString k₀ → BitString (m * ℓ),
            (if i₀ ≤ m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, eAll w u r)) then
              (2 : ℝ) ^ (m * K - #(univ.biUnion fun u : Fin K =>
                univ.image fun r : Fin m => (r, eAll w u r))) else 0) :=
          Finset.expect_le_expect fun w _ => hpt_w w
      _ = ∑ i ∈ Icc i₀ (m * K),
            (2 : ℝ) ^ i *
              ((#{v : Fin K → Fin m → Fin (2 ^ ℓ) |
                  #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
                    m * K - i} : ℝ) /
                (Fintype.card (Fin K → Fin m → Fin (2 ^ ℓ)) : ℝ)) := hreidx.trans hfib
      _ ≤ ∑ i ∈ Icc i₀ (m * K), (1 / 4 : ℝ) ^ i := sum_le_sum hterm_le
      _ ≤ (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := hgeom
  -- Step 3: Split `(y0, y1)` into good (`∀ j, y0 j ≠ y1 j`) and bad pairs.
  let isGood (p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : Prop :=
    ∀ j : Fin k₀, p.1 j ≠ p.2 j
  have hgood_bound (y0 y1 : Fin k₀ → BitString n) (hgood : isGood (y0, y1)) :
      𝔼 ss : BitString n × BitString n,
          Φ (fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
            (combY y0 y1 u.2)) ≤
        (2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
    have hinj : Function.Injective (combY y0 y1) := by
      intro z₁ z₂ hEq
      funext j
      have hj := congrFun hEq j
      simp only [combY] at hj
      cases hz₁ : z₁ j <;> cases hz₂ : z₂ j <;> simp_all [hgood j, (hgood j).symm]
    let gY : BitString n → (BitString k₀ → BitString (m * ℓ)) := fun s z =>
      explicitBlockBits k₀ m ℓ n s (combY y0 y1 z)
    let DY : PMF (BitString k₀ → BitString (m * ℓ)) :=
      (PMF.uniformOfFintype (BitString n)).map gY
    let UY : PMF (BitString k₀ → BitString (m * ℓ)) :=
      PMF.uniformOfFintype (BitString k₀ → BitString (m * ℓ))
    have hdist_DY : dist DY UY ≤
        Real.sqrt ((2 : ℝ) ^ (K₀ * (m * ℓ))) *
          ((K₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2)) / 2 := by
      simpa only [DY, UY, gY, K₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        dist_explicitBlockBits_le (m := m) (ℓ := ℓ) hn (combY y0 y1) hinj
    let pairToW : (BitString k₀ → BitString (m * ℓ)) × (BitString k₀ → BitString (m * ℓ)) ≃
        (Bool × BitString k₀ → BitString (m * ℓ)) :=
      { toFun := fun q u => if u.1 then q.2 u.2 else q.1 u.2
        invFun := fun w => (fun z => w (false, z), fun z => w (true, z))
        left_inv := fun _ => by ext <;> simp
        right_inv := fun w => by funext ⟨b, z⟩; cases b <;> simp }
    let D2 := DY.bind fun a => DY.map fun b => (a, b)
    let U2 := UY.bind fun a => UY.map fun b => (a, b)
    have hdist_D2 : dist D2 U2 ≤ 2 * dist DY UY := dist_prod_self_le DY UY
    -- Express the two expectations as sums against `D2` and `U2`.
    let score : (BitString k₀ → BitString (m * ℓ)) × (BitString k₀ → BitString (m * ℓ)) → ℝ :=
      fun q => Φ (pairToW q) / (2 : ℝ) ^ (m * K)
    have hscore0 (q : _) : 0 ≤ score q := div_nonneg (hΦ_nonneg _) (by positivity)
    have hscore1 (q : _) : score q ≤ 1 := (div_le_one (by positivity)).mpr (hΦ_le_pow _)
    have hdiff := Cslib.Probability.PMF.abs_sum_mul_sub_le_dist D2 U2 score hscore0 hscore1
    have hD2_exp : ∑ q, (D2 q).toReal * score q =
        (𝔼 ss : BitString n × BitString n, Φ (pairToW (gY ss.1, gY ss.2))) / (2 : ℝ) ^ (m * K) := by
      have hD2_eq : D2 = (PMF.uniformOfFintype (BitString n × BitString n)).map
          (fun ss => (gY ss.1, gY ss.2)) := by
        ext ⟨a, b⟩
        rw [PMF.bind_apply, tsum_fintype, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · have hmap_b : (DY.map fun b' => (a, b')) (a, b) = DY b := by
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [show (a, b) ≠
              (a, b') from fun h => hb' (congrArg Prod.snd h).symm]
            · intro h; exact absurd (mem_univ b) h
          rw [hmap_b]
          simp only [DY, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
            Fintype.card_prod, Nat.cast_mul,
            ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
          rw [Finset.sum_mul]
          refine sum_congr rfl fun s₁ _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun s₂ _ => ?_
          by_cases h1 : a = gY s₁ <;> by_cases h2 : b = gY s₂ <;> simp [h1, h2]
        · intro a' _ ha'
          have h0 : (DY.map fun b' => (a', b')) (a, b) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun b' _ => by
              simp [show (a, b) ≠ (a', b') from fun h => ha' (congrArg Prod.fst h).symm]
          rw [h0, mul_zero]
        · intro h; exact absurd (mem_univ a) h
      have hsum_map : ∑ q, (D2 q).toReal * score q =
          ∑ ss : BitString n × BitString n,
            ((PMF.uniformOfFintype (BitString n × BitString n)) ss).toReal *
              score (gY ss.1, gY ss.2) := by
        rw [hD2_eq]
        simp_rw [PMF.map_apply, tsum_fintype]
        trans ∑ q, ∑ ss : BitString n × BitString n,
            (if q = (gY ss.1, gY ss.2) then
              ((PMF.uniformOfFintype (BitString n × BitString n)) ss).toReal * score q else 0)
        · refine sum_congr rfl fun q _ => ?_
          rw [ENNReal.toReal_sum (fun ss _ => by split_ifs <;> simp), Finset.sum_mul]
          refine sum_congr rfl fun ss _ => ?_
          split_ifs <;> simp
        · rw [Finset.sum_comm]
          refine sum_congr rfl fun ss _ => ?_
          rw [Finset.sum_eq_single (gY ss.1, gY ss.2)]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (mem_univ _) h
      rw [hsum_map]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, score,
        Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hU2_exp : ∑ q, (U2 q).toReal * score q =
        (𝔼 w : Bool × BitString k₀ → BitString (m * ℓ), Φ w) / (2 : ℝ) ^ (m * K) := by
      have hU2_eq : U2 = PMF.uniformOfFintype _ := by
        ext ⟨a, b⟩
        rw [PMF.bind_apply, tsum_fintype, sum_eq_single a]
        · have hmap_b : (UY.map fun b' => (a, b')) (a, b) = UY b := by
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [show (a, b) ≠
              (a, b') from fun h => hb' (congrArg Prod.snd h).symm]
            · intro h; exact absurd (mem_univ b) h
          rw [hmap_b]
          simp only [UY, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
            ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
        · intro a' _ ha'
          have h0 : (UY.map fun b' => (a', b')) (a, b) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun b' _ => by
              simp [show (a, b) ≠ (a', b') from fun h => ha' (congrArg Prod.fst h).symm]
          rw [h0, mul_zero]
        · intro h; exact absurd (mem_univ a) h
      rw [hU2_eq]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, score,
        ← Finset.sum_div, ← Finset.mul_sum]
      rw [Fintype.sum_equiv pairToW _ (fun w => Φ w) (fun _ => rfl),
        Fintype.card_congr pairToW, Fintype.expect_eq_sum_div_card]
      field_simp
    rw [hD2_exp, hU2_exp] at hdiff
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m * K) := by positivity
    have hgap : (𝔼 ss : BitString n × BitString n, Φ (pairToW (gY ss.1, gY ss.2))) -
        (𝔼 w : Bool × BitString k₀ → BitString (m * ℓ), Φ w) ≤
        (2 : ℝ) ^ (m * K) * dist D2 U2 := by
      have h1 := (le_abs_self _).trans hdiff
      rw [← sub_div, div_le_iff₀ hpow_pos] at h1
      linarith
    have hdist_final : (2 : ℝ) ^ (m * K) * dist D2 U2 ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := by
      calc (2 : ℝ) ^ (m * K) * dist D2 U2
          ≤ (2 : ℝ) ^ (m * K) * (2 * dist DY UY) :=
            mul_le_mul_of_nonneg_left hdist_D2 (by positivity)
        _ ≤ (2 : ℝ) ^ (m * K) * (2 * (Real.sqrt ((2 : ℝ) ^ (K₀ * (m * ℓ))) *
              ((K₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2)) / 2)) := by gcongr
        _ = (2 : ℝ) ^ (m * K) * Real.sqrt ((2 : ℝ) ^ (K₀ * (m * ℓ))) *
              ((K₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2)) := by ring
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := by simpa [K₀] using hprg_bound
    have heq_lhs : (𝔼 ss : BitString n × BitString n,
        Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1) (combY y0 y1 u.2)) =
        𝔼 ss : BitString n × BitString n, Φ (pairToW (gY ss.1, gY ss.2)) := by
      refine Finset.expect_congr rfl fun ss _ => ?_
      congr 1; funext ⟨b, z⟩; cases b <;> rfl
    rw [heq_lhs]
    linarith
  have hbad_prob :
      (#{p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n) | ¬isGood p} : ℝ) /
        (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) ≤
      (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
    have hsub : (univ.filter fun p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n) => ¬isGood p) ⊆
        univ.biUnion fun j : Fin k₀ =>
          univ.filter fun p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n) => p.1 j = p.2 j := by
      intro p hp
      have hne := (mem_filter.mp hp).2
      simp only [isGood, not_forall, not_not] at hne
      obtain ⟨j, hj⟩ := hne
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ p, hj⟩⟩
    have hcard_j (j : Fin k₀) :
        #{p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n) | p.1 j = p.2 j} * 2 ^ n =
          Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) := by
      let e : {p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n) // p.1 j = p.2 j} ×
          BitString n ≃ (Fin k₀ → BitString n) × (Fin k₀ → BitString n) :=
        { toFun := fun q => (q.1.1.1, Function.update q.1.1.2 j (q.1.1.2 j + q.2))
          invFun := fun p => (⟨(p.1, Function.update p.2 j (p.1 j)), by simp⟩, p.1 j + p.2 j)
          left_inv := fun ⟨⟨⟨y0, y1⟩, hEq⟩, d⟩ => by
            refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
            · funext i
              by_cases hi : i = j
              · subst hi; simp only [Function.update_self]; exact hEq
              · simp [hi]
            · dsimp only
              rw [Function.update_self, show y0 j = y1 j from hEq]
              funext t; simp only [Pi.add_apply]; cases y1 j t <;> cases d t <;> rfl
          right_inv := fun ⟨y0, y1⟩ => by
            refine Prod.ext rfl ?_
            funext i
            by_cases hi : i = j
            · subst hi
              simp only [Function.update_self]
              funext t; simp only [Pi.add_apply]; cases y0 i t <;> cases y1 i t <;> rfl
            · simp [hi] }
      have := Fintype.card_congr e
      simpa [Fintype.card_prod, Fintype.card_subtype] using this
    have htot_pos : (0 : ℝ) < Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) := by
      positivity
    rw [div_le_iff₀ htot_pos, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    calc (#{p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n) | ¬isGood p} : ℝ)
        ≤ ∑ j : Fin k₀, (#{p : (Fin k₀ → BitString n) × (Fin k₀ →
          BitString n) | p.1 j = p.2 j} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ = ∑ _j : Fin k₀,
            (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) / (2 : ℝ) ^ n :=
          sum_congr rfl fun j _ => by rw [eq_div_iff (by positivity)]; exact_mod_cast hcard_j j
      _ = (k₀ : ℝ) / (2 : ℝ) ^ n *
            (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Combine good and bad `(y0, y1)` pairs.
  calc NOF.discrepancy (explicitSepDist k₀ hfit μ) (explicitSepH k₀ hfit h) ^ K
      ≤ (∑ p : (Fin k₀ → BitString n) × (Fin k₀ → BitString n),
          𝔼 ss : BitString n × BitString n,
            Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
              (combY p.1 p.2 u.2)) /
          (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) :=
        hdisc_le.trans_eq (Fintype.expect_eq_sum_div_card _)
    _ = (∑ p ∈ univ.filter isGood,
          𝔼 ss : BitString n × BitString n,
            Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
              (combY p.1 p.2 u.2)) /
          (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) +
        (∑ p ∈ univ.filter (fun p => ¬isGood p),
          𝔼 ss : BitString n × BitString n,
            Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
              (combY p.1 p.2 u.2)) /
          (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) := by
        rw [← add_div, sum_filter_add_sum_filter_not]
    _ ≤ ((2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1)) +
          (2 : ℝ) ^ (-(n : ℝ) / 4) := by
        have hgood_part :
            (∑ p ∈ univ.filter isGood,
              𝔼 ss : BitString n × BitString n,
                Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
                  (combY p.1 p.2 u.2)) /
              (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) ≤
            (2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
          calc _ ≤ (∑ _p ∈ univ.filter isGood,
                ((2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1))) /
                (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) := by
                gcongr with p hp
                exact hgood_bound p.1 p.2 (mem_filter.mp hp).2
            _ = (#(univ.filter isGood) : ℝ) /
                  (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) *
                  ((2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1)) := by
                rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
            _ ≤ 1 * ((2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1)) := by
                gcongr
                rw [div_le_one (by positivity)]
                exact_mod_cast card_le_univ _
            _ = _ := one_mul _
        have hbad_part :
            (∑ p ∈ univ.filter (fun p => ¬isGood p),
              𝔼 ss : BitString n × BitString n,
                Φ fun u => explicitBlockBits k₀ m ℓ n (if u.1 then ss.2 else ss.1)
                  (combY p.1 p.2 u.2)) /
              (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) ≤
            (2 : ℝ) ^ (-(n : ℝ) / 4) := by
          calc _ ≤ (∑ _p ∈ univ.filter (fun p => ¬isGood p), (2 : ℝ) ^ (m * K - m)) /
                (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) := by
                gcongr with p _
                exact Finset.expect_le univ_nonempty fun ss _ => hΦ_le _
            _ = (#(univ.filter (fun p => ¬isGood p)) : ℝ) /
                  (Fintype.card ((Fin k₀ → BitString n) × (Fin k₀ → BitString n)) : ℝ) *
                  (2 : ℝ) ^ (m * K - m) := by
                rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
            _ ≤ ((k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ (m * K - m) :=
                mul_le_mul_of_nonneg_right hbad_prob (by positivity)
            _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := hbad_bound
        linarith
    _ = 2 * (2 : ℝ) ^ (-(n : ℝ) / 4) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by ring

end Papers.toc_v006a010
