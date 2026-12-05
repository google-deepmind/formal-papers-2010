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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Cslib.Probability.PMF
public import Papers.toc_v006a006.Models
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import Papers.toc_v006a006.WhpReduction

/-!
# Pairwise-Independent Prime Hash, Bit Decoding, and Von Neumann Extraction

This module provides the derandomization and randomness-extraction primitives used in the
randomized `MAX_n` algorithm (Theorem 1.3) and deterministic random-noise `MAX_n` algorithm
(Corollary 1.4) of Goyal–Saks:

1. **2-Universal Prime Hash (`hashSet`)**: for a prime `p > n`, sampling `(a, b) ∈ (ZMod p)²`
   and taking `{i : Fin n | (a * i + b).val < K}` produces pairwise-independent indicators with
   exact marginal `K / p`, yielding elementary Markov (`hashSet_card_gt_le`) and Chebyshev
   (`hashSet_disjoint_le`) tail bounds.
2. **Near-Uniform `O(log n)`-Bit Decoder (`decodeFourZMod`)**: decodes `8 * B` uniform random
   bits (`B = Nat.clog 2 p + 4`) into a 4-tuple `(a₁, b₁, a₂, b₂) ∈ (ZMod p)^4` whose pointwise
   mass exceeds `1 / p^4` by at most a factor `102 / 100`.
3. **One-Round Parallel Von Neumann Extractor (`vnExtractTree`)**: makes `2 * (n / 2)` parallel
   queries to a single comparison pair `(0, 1)`, extracts `M` unbiased bits via pair-swap symmetry
   (`vnExtractTree_some_le`), and fails to extract `M` bits with Chebyshev-bounded probability
   (`vnExtractTree_none_le`).
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### 2-Universal Prime Hash `hashSet` -/

/-- Subset of `Fin n` selected by the affine hash `i ↦ (a * i + b).val < K` over `ZMod p`. -/
@[expose] def hashSet (n p K : ℕ) (ab : ZMod p × ZMod p) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (ab.1 * (i.val : ZMod p) + ab.2).val < K

private theorem card_zmod_val_lt (p K : ℕ) [Fact p.Prime] (hK : K ≤ p) :
    (Finset.univ.filter fun x : ZMod p => x.val < K).card = K := by
  have hbij : (Finset.univ.filter fun x : ZMod p => x.val < K).card =
      (Finset.univ : Finset (Fin K)).card := by
    symm
    refine Finset.card_bij (fun k _ => (k.val : ZMod p)) ?_ ?_ ?_
    · intro k _
      have hlt : k.val < p := lt_of_lt_of_le k.isLt hK
      simp [ZMod.val_natCast_of_lt hlt, k.isLt]
    · intro k₁ _ k₂ _ h
      have h1 : k₁.val < p := lt_of_lt_of_le k₁.isLt hK
      have h2 : k₂.val < p := lt_of_lt_of_le k₂.isLt hK
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      exact Fin.ext hv
    · intro x hx
      have hlt : x.val < K := (Finset.mem_filter.mp hx).2
      exact ⟨⟨x.val, hlt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩
  simpa using hbij

private theorem card_hash_hit_one (n p K : ℕ) [Fact p.Prime] (hK : K ≤ p) (i : Fin n) :
    (Finset.univ.filter fun ab : ZMod p × ZMod p => i ∈ hashSet n p K ab).card = p * K := by
  let S : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => y.val < K
  have hbij : (Finset.univ.filter fun ab : ZMod p × ZMod p => i ∈ hashSet n p K ab).card =
      ((Finset.univ : Finset (ZMod p)) ×ˢ S).card := by
    refine Finset.card_bij (fun ab _ => (ab.1, ab.1 * (i.val : ZMod p) + ab.2)) ?_ ?_ ?_
    · intro ab hab
      have hmem := (Finset.mem_filter.mp hab).2
      simp only [hashSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
    · intro ab₁ _ ab₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      apply Prod.ext h1
      rw [h1] at h2
      exact add_left_cancel h2
    · intro ay hay
      rcases Finset.mem_product.mp hay with ⟨_, hy⟩
      have hlt : ay.2.val < K := (Finset.mem_filter.mp hy).2
      refine ⟨(ay.1, ay.2 - ay.1 * (i.val : ZMod p)), ?_, ?_⟩
      · simp [hashSet, hlt]
      · exact Prod.ext rfl (by ring)
  rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card, card_zmod_val_lt p K hK]

private theorem card_hash_hit_two (n p K : ℕ) [Fact p.Prime] (hnp : n < p) (hK : K ≤ p)
    {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter fun ab : ZMod p × ZMod p =>
      i ∈ hashSet n p K ab ∧ j ∈ hashSet n p K ab).card = K * K := by
  let S : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => y.val < K
  have hdi_lt : i.val < p := lt_trans i.isLt hnp
  have hdj_lt : j.val < p := lt_trans j.isLt hnp
  have hne : (i.val : ZMod p) ≠ (j.val : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hdi_lt, ZMod.val_natCast_of_lt hdj_lt] at hv
    exact hij (Fin.ext hv)
  let d : ZMod p := (i.val : ZMod p) - (j.val : ZMod p)
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hbij : (Finset.univ.filter fun ab : ZMod p × ZMod p =>
      i ∈ hashSet n p K ab ∧ j ∈ hashSet n p K ab).card = (S ×ˢ S).card := by
    refine Finset.card_bij
      (fun ab _ => (ab.1 * (i.val : ZMod p) + ab.2, ab.1 * (j.val : ZMod p) + ab.2)) ?_ ?_ ?_
    · intro ab hab
      rcases (Finset.mem_filter.mp hab).2 with ⟨hi, hj⟩
      simp only [hashSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    · intro ab₁ _ ab₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hsub : (ab₁.1 - ab₂.1) * d = 0 := by
        dsimp only [d]
        linear_combination h1 - h2
      have ha : ab₁.1 = ab₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hd)
      rw [ha] at h1
      exact Prod.ext ha (add_left_cancel h1)
    · intro uv huv
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      have hu_lt : uv.1.val < K := (Finset.mem_filter.mp hu).2
      have hv_lt : uv.2.val < K := (Finset.mem_filter.mp hv).2
      let a : ZMod p := (uv.1 - uv.2) * d⁻¹
      let b : ZMod p := uv.1 - a * (i.val : ZMod p)
      have ha_i : a * (i.val : ZMod p) + b = uv.1 := by dsimp only [b]; ring
      have ha_j : a * (j.val : ZMod p) + b = uv.2 := by
        have hmul : a * d = uv.1 - uv.2 := by
          dsimp only [a]
          rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
        dsimp only [b, d] at hmul ⊢
        linear_combination -hmul
      refine ⟨(a, b), ?_, Prod.ext ha_i ha_j⟩
      simp [hashSet, ha_i, ha_j, hu_lt, hv_lt]
  rw [hbij, Finset.card_product, card_zmod_val_lt p K hK]

/-- First moment of `|W ∩ hashSet n p K ab|` summed over `(ZMod p)²`. -/
theorem sum_hashSet_inter_card (n p K : ℕ) [Fact p.Prime] (hK : K ≤ p) (W : Finset (Fin n)) :
    ∑ ab : ZMod p × ZMod p, ((W ∩ hashSet n p K ab).card : ℝ) =
      (p : ℝ) * (K : ℝ) * (W.card : ℝ) := by
  have hrew : ∀ ab : ZMod p × ZMod p,
      ((W ∩ hashSet n p K ab).card : ℝ) =
        ∑ i ∈ W, if i ∈ hashSet n p K ab then (1 : ℝ) else 0 := fun ab => by
    rw [Finset.sum_boole]
    congr 1
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ W,
      (∑ ab : ZMod p × ZMod p, if i ∈ hashSet n p K ab then (1 : ℝ) else 0) =
        (p : ℝ) * (K : ℝ) := fun i _ => by
    rw [Finset.sum_boole, card_hash_hit_one n p K hK i, Nat.cast_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Second central moment of `|W ∩ hashSet n p K ab|` over `(ZMod p)²` is at most
`p * K * |W|`. -/
theorem sum_hashSet_inter_sq_sub_le (n p K : ℕ) [Fact p.Prime] (hnp : n < p) (hK : K ≤ p)
    (W : Finset (Fin n)) :
    ∑ ab : ZMod p × ZMod p,
        (((W ∩ hashSet n p K ab).card : ℝ) - (W.card : ℝ) * (K : ℝ) / (p : ℝ)) ^ 2 ≤
      (p : ℝ) * (K : ℝ) * (W.card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let μ : ℝ := (W.card : ℝ) * (K : ℝ) / (p : ℝ)
  have hsq_sum : ∑ ab : ZMod p × ZMod p, ((W ∩ hashSet n p K ab).card : ℝ) ^ 2 =
      (W.card : ℝ) * (p : ℝ) * (K : ℝ) +
        (W.card : ℝ) * ((W.card : ℝ) - 1) * (K : ℝ) ^ 2 := by
    have hrew : ∀ ab : ZMod p × ZMod p,
        ((W ∩ hashSet n p K ab).card : ℝ) ^ 2 =
          ∑ i ∈ W, ∑ j ∈ W,
            if i ∈ hashSet n p K ab ∧ j ∈ hashSet n p K ab then (1 : ℝ) else 0 := fun ab => by
      have h1 : ((W ∩ hashSet n p K ab).card : ℝ) =
          ∑ i ∈ W, if i ∈ hashSet n p K ab then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        congr 1
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hswap : ∀ i ∈ W,
        (∑ ab : ZMod p × ZMod p, ∑ j ∈ W,
            if i ∈ hashSet n p K ab ∧ j ∈ hashSet n p K ab then (1 : ℝ) else 0) =
          (p : ℝ) * (K : ℝ) + ((W.card : ℝ) - 1) * (K : ℝ) ^ 2 := fun i hi => by
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ hi]
      have hdiag : (∑ ab : ZMod p × ZMod p,
          if i ∈ hashSet n p K ab ∧ i ∈ hashSet n p K ab then (1 : ℝ) else 0) =
          (p : ℝ) * (K : ℝ) := by
        have : (∑ ab : ZMod p × ZMod p,
            if i ∈ hashSet n p K ab ∧ i ∈ hashSet n p K ab then (1 : ℝ) else 0) =
            ∑ ab : ZMod p × ZMod p, if i ∈ hashSet n p K ab then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun ab _ => by simp
        rw [this, Finset.sum_boole, card_hash_hit_one n p K hK i, Nat.cast_mul]
      have hoff : ∑ j ∈ W.erase i, ∑ ab : ZMod p × ZMod p,
          (if i ∈ hashSet n p K ab ∧ j ∈ hashSet n p K ab then (1 : ℝ) else 0) =
          ((W.card : ℝ) - 1) * (K : ℝ) ^ 2 := by
        have hper : ∀ j ∈ W.erase i,
            (∑ ab : ZMod p × ZMod p,
              if i ∈ hashSet n p K ab ∧ j ∈ hashSet n p K ab then (1 : ℝ) else 0) =
              (K : ℝ) ^ 2 := fun j hj => by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [Finset.sum_boole, card_hash_hit_two n p K hnp hK hij, Nat.cast_mul, sq]
        rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((W.erase i).card : ℝ) = (W.card : ℝ) - 1 := by
          have h1 : (W.erase i).card + 1 = W.card := Finset.card_erase_add_one hi
          have : ((W.erase i).card : ℝ) + 1 = (W.card : ℝ) := by exact_mod_cast h1
          linarith
        rw [hcard]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexp : ∑ ab : ZMod p × ZMod p, (((W ∩ hashSet n p K ab).card : ℝ) - μ) ^ 2 =
      (∑ ab : ZMod p × ZMod p, ((W ∩ hashSet n p K ab).card : ℝ) ^ 2) -
        2 * μ * (∑ ab : ZMod p × ZMod p, ((W ∩ hashSet n p K ab).card : ℝ)) +
        (Fintype.card (ZMod p × ZMod p) : ℝ) * μ ^ 2 := by
    have h1 : ∀ ab : ZMod p × ZMod p,
        (((W ∩ hashSet n p K ab).card : ℝ) - μ) ^ 2 =
          ((W ∩ hashSet n p K ab).card : ℝ) ^ 2 -
            2 * μ * ((W ∩ hashSet n p K ab).card : ℝ) + μ ^ 2 := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hsq_sum, sum_hashSet_inter_card n p K hK W]
  have hcard_prod : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  rw [hcard_prod]
  have halg : (W.card : ℝ) * (p : ℝ) * (K : ℝ) + (W.card : ℝ) * ((W.card : ℝ) - 1) * (K : ℝ) ^ 2 -
      2 * μ * ((p : ℝ) * (K : ℝ) * (W.card : ℝ)) + (p : ℝ) ^ 2 * μ ^ 2 =
      (p : ℝ) * (K : ℝ) * (W.card : ℝ) - (W.card : ℝ) * (K : ℝ) ^ 2 := by
    dsimp only [μ]
    field_simp [hp_pos.ne']
    ring
  rw [halg]
  have hnn : 0 ≤ (W.card : ℝ) * (K : ℝ) ^ 2 := by positivity
  linarith

/-- Markov tail bound for `|W ∩ hashSet n p K ab|`: the fraction of `(a, b) ∈ (ZMod p)²` with
`M < |W ∩ hashSet n p K ab|` is at most `(|W| * K / p) / M`. -/
theorem hashSet_card_gt_le (n p K : ℕ) [Fact p.Prime] (hK : K ≤ p) (W : Finset (Fin n))
    {M : ℝ} (hM : 0 < M) :
    ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
        M < ((W ∩ hashSet n p K ab).card : ℝ)).card : ℝ) / (p : ℝ) ^ 2 ≤
      ((W.card : ℝ) * (K : ℝ) / (p : ℝ)) / M := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmarkov :
      M * ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
          M < ((W ∩ hashSet n p K ab).card : ℝ)).card : ℝ) ≤
        ∑ ab : ZMod p × ZMod p, ((W ∩ hashSet n p K ab).card : ℝ) := by
    calc M * ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
              M < ((W ∩ hashSet n p K ab).card : ℝ)).card : ℝ)
        = ∑ _ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p =>
            M < ((W ∩ hashSet n p K ab).card : ℝ)), M := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p =>
            M < ((W ∩ hashSet n p K ab).card : ℝ)), ((W ∩ hashSet n p K ab).card : ℝ) :=
            Finset.sum_le_sum fun ab hab => (Finset.mem_filter.mp hab).2.le
      _ ≤ ∑ ab : ZMod p × ZMod p, ((W ∩ hashSet n p K ab).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  rw [sum_hashSet_inter_card n p K hK W] at hmarkov
  rw [div_le_iff₀ (sq_pos_of_pos hp_pos), div_mul_eq_mul_div, le_div_iff₀ hM]
  have hEq : (W.card : ℝ) * (K : ℝ) / (p : ℝ) * (p : ℝ) ^ 2 = (p : ℝ) * (K : ℝ) * (W.card : ℝ) := by
    field_simp [hp_pos.ne']
  linarith

/-- Chebyshev emptiness bound for `W ∩ hashSet n p K ab`: the fraction of `(a, b) ∈ (ZMod p)²`
with `W ∩ hashSet n p K ab = ∅` is at most `p / (|W| * K)`. -/
theorem hashSet_disjoint_le (n p K : ℕ) [Fact p.Prime] (hnp : n < p) (hK : K ≤ p) (hK0 : 0 < K)
    {W : Finset (Fin n)} (hW : W.Nonempty) :
    ((Finset.univ.filter fun ab : ZMod p × ZMod p => W ∩ hashSet n p K ab = ∅).card : ℝ) /
        (p : ℝ) ^ 2 ≤
      (p : ℝ) / ((W.card : ℝ) * (K : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK0
  let μ : ℝ := (W.card : ℝ) * (K : ℝ) / (p : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hvar := sum_hashSet_inter_sq_sub_le n p K hnp hK W
  have hcheb :
      μ ^ 2 * ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
          W ∩ hashSet n p K ab = ∅).card : ℝ) ≤
        (p : ℝ) * (K : ℝ) * (W.card : ℝ) := by
    calc μ ^ 2 * ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
              W ∩ hashSet n p K ab = ∅).card : ℝ)
        = ∑ _ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p => W ∩ hashSet n p K ab = ∅),
            μ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p => W ∩ hashSet n p K ab = ∅),
            (((W ∩ hashSet n p K ab).card : ℝ) - μ) ^ 2 := by
            refine Finset.sum_congr rfl fun ab hab => ?_
            have hemp : W ∩ hashSet n p K ab = ∅ := (Finset.mem_filter.mp hab).2
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, neg_sq]
      _ ≤ ∑ ab : ZMod p × ZMod p, (((W ∩ hashSet n p K ab).card : ℝ) - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ (p : ℝ) * (K : ℝ) * (W.card : ℝ) := hvar
  rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) (mul_pos hW_pos hK_pos)]
  have hkey : ((W.card : ℝ) * (K : ℝ)) ^ 2 *
      ((Finset.univ.filter fun ab : ZMod p × ZMod p => W ∩ hashSet n p K ab = ∅).card : ℝ) ≤
      (p : ℝ) ^ 3 * ((W.card : ℝ) * (K : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcheb (sq_nonneg (p : ℝ))
    have hL : (p : ℝ) ^ 2 * (μ ^ 2 * ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
        W ∩ hashSet n p K ab = ∅).card : ℝ)) =
        ((W.card : ℝ) * (K : ℝ)) ^ 2 *
          ((Finset.univ.filter fun ab : ZMod p × ZMod p =>
            W ∩ hashSet n p K ab = ∅).card : ℝ) := by
      dsimp only [μ]
      field_simp [hp_pos.ne']
    have hR : (p : ℝ) ^ 2 * ((p : ℝ) * (K : ℝ) * (W.card : ℝ)) =
        (p : ℝ) ^ 3 * ((W.card : ℝ) * (K : ℝ)) := by ring
    linarith
  have hwk_pos : 0 < (W.card : ℝ) * (K : ℝ) := mul_pos hW_pos hK_pos
  nlinarith

/-! ### Near-Uniform `O(log n)`-Bit Decoder into `(ZMod p)^4` -/

/-- Canonical bijection splitting `8 * B` bits into four `2 * B`-bit blocks. -/
private noncomputable def fourBlockEquiv (B : ℕ) :
    (Fin (8 * B) → Bool) ≃
      (Fin (2 ^ (2 * B)) × Fin (2 ^ (2 * B))) × (Fin (2 ^ (2 * B)) × Fin (2 ^ (2 * B))) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
    rw [show 8 * B = (2 * B + 2 * B) + (2 * B + 2 * B) by omega, pow_add, pow_add])

/-- Decode `8 * B` random bits into two pairs `(a₁, b₁), (a₂, b₂) ∈ (ZMod p)²` by reducing each
`2 * B`-bit integer modulo `p`. -/
noncomputable def decodeFourZMod (p B : ℕ) (bits : Fin (8 * B) → Bool) :
    (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
  let ((u₁, v₁), (u₂, v₂)) := fourBlockEquiv B bits
  (((u₁.val : ZMod p), (v₁.val : ZMod p)), ((u₂.val : ZMod p), (v₂.val : ZMod p)))

private theorem card_fin_natCast_eq_le (p N : ℕ) [Fact p.Prime] (z : ZMod p) :
    (Finset.univ.filter fun u : Fin N => (u.val : ZMod p) = z).card ≤ N / p + 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hinj : Set.InjOn (fun u : Fin N => u.val / p)
      ((Finset.univ.filter fun u : Fin N => (u.val : ZMod p) = z) : Set (Fin N)) := by
    intro u₁ hu₁ u₂ hu₂ hdiv
    dsimp only at hdiv
    have h1 : (u₁.val : ZMod p) = z := (Finset.mem_filter.mp hu₁).2
    have h2 : (u₂.val : ZMod p) = z := (Finset.mem_filter.mp hu₂).2
    have hmod1 : u₁.val % p = z.val := by rw [← h1, ZMod.val_natCast]
    have hmod2 : u₂.val % p = z.val := by rw [← h2, ZMod.val_natCast]
    have heq : u₁.val = u₂.val := by
      have d1 := Nat.div_add_mod u₁.val p
      have d2 := Nat.div_add_mod u₂.val p
      rw [hdiv, hmod1, ← hmod2] at d1
      omega
    exact Fin.ext heq
  have hmaps : Finset.image (fun u : Fin N => u.val / p)
      (Finset.univ.filter fun u : Fin N => (u.val : ZMod p) = z) ⊆ Finset.range (N / p + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right u.isLt.le))
  calc (Finset.univ.filter fun u : Fin N => (u.val : ZMod p) = z).card
      = (Finset.image (fun u : Fin N => u.val / p)
          (Finset.univ.filter fun u : Fin N => (u.val : ZMod p) = z)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / p + 1)).card := Finset.card_le_card hmaps
    _ = N / p + 1 := Finset.card_range _

/-- Pointwise fiber-size bound: for `B = Nat.clog 2 p + 4`, every 4-tuple `t ∈ ((ZMod p)²)²` has
probability at most `(102 / 100) / p^4` under uniform `8 * B` random bits. -/
theorem decodeFourZMod_fiber_ratio_le (p B : ℕ) [Fact p.Prime] (hB : Nat.clog 2 p + 4 ≤ B)
    (t : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :
    ((Finset.univ.filter fun bits : Fin (8 * B) → Bool => decodeFourZMod p B bits = t).card : ℝ) /
        (2 : ℝ) ^ (8 * B) ≤
      (102 / 100 : ℝ) / (p : ℝ) ^ 4 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  let N : ℕ := 2 ^ (2 * B)
  have hN_ge : 256 * p ≤ N := by
    have hp_le : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by norm_num) p
    have h2B : Nat.clog 2 p + 8 ≤ 2 * B := by omega
    calc 256 * p = 2 ^ 8 * p := by norm_num
      _ ≤ 2 ^ 8 * 2 ^ Nat.clog 2 p := Nat.mul_le_mul_left _ hp_le
      _ = 2 ^ (Nat.clog 2 p + 8) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by norm_num) h2B
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN_ge)
  let F : ZMod p → Finset (Fin N) := fun z =>
    Finset.univ.filter fun u : Fin N => (u.val : ZMod p) = z
  have hfiber_card :
      (Finset.univ.filter fun bits : Fin (8 * B) → Bool => decodeFourZMod p B bits = t).card =
        (F t.1.1).card * (F t.1.2).card * (F t.2.1).card * (F t.2.2).card := by
    have hbij :
        (Finset.univ.filter fun bits : Fin (8 * B) → Bool => decodeFourZMod p B bits = t).card =
          (((F t.1.1 ×ˢ F t.1.2) ×ˢ (F t.2.1 ×ˢ F t.2.2))).card := by
      refine Finset.card_bij (fun bits _ => fourBlockEquiv B bits) ?_ ?_ ?_
      · intro bits hbits
        have heq := (Finset.mem_filter.mp hbits).2
        dsimp only [decodeFourZMod] at heq
        rcases hfb : fourBlockEquiv B bits with ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
        rw [hfb] at heq
        rcases t with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩,
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩⟩
      · intro b₁ _ b₂ _ h
        exact (fourBlockEquiv B).injective h
      · intro q hq
        refine ⟨(fourBlockEquiv B).symm q, ?_, (fourBlockEquiv B).apply_symm_apply q⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_product.mp hq1 with ⟨h1, h2⟩
        rcases Finset.mem_product.mp hq2 with ⟨h3, h4⟩
        rcases q with ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
        rcases t with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3 h4
        simp [decodeFourZMod, h1, h2, h3, h4]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product]
    ring
  have hle_pow :
      ((Finset.univ.filter fun bits : Fin (8 * B) → Bool => decodeFourZMod p B bits = t).card : ℝ) ≤
        ((N / p + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hfiber_card]
    have h1 := card_fin_natCast_eq_le p N t.1.1
    have h2 := card_fin_natCast_eq_le p N t.1.2
    have h3 := card_fin_natCast_eq_le p N t.2.1
    have h4 := card_fin_natCast_eq_le p N t.2.2
    have hprod : (F t.1.1).card * (F t.1.2).card * (F t.2.1).card * (F t.2.2).card ≤
        (N / p + 1) ^ 4 := by
      have hm12 := Nat.mul_le_mul h1 h2
      have hm34 := Nat.mul_le_mul h3 h4
      calc (F t.1.1).card * (F t.1.2).card * (F t.2.1).card * (F t.2.2).card
          = ((F t.1.1).card * (F t.1.2).card) * ((F t.2.1).card * (F t.2.2).card) := by ring
        _ ≤ ((N / p + 1) * (N / p + 1)) * ((N / p + 1) * (N / p + 1)) := Nat.mul_le_mul hm12 hm34
        _ = (N / p + 1) ^ 4 := by ring
    exact_mod_cast hprod
  have h2_8B : (2 : ℝ) ^ (8 * B) = (N : ℝ) ^ 4 := by
    dsimp only [N]
    push_cast
    rw [← pow_mul]
    congr 1; omega
  have hratio_one : ((N / p + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (257 / 256 : ℝ) / (p : ℝ) := by
    have hdiv_le : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    have h1_le : (1 : ℝ) / (N : ℝ) ≤ (1 / 256 : ℝ) / (p : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hp_r]
      have hN_ge_r : 256 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have hsplit : ((N / p + 1 : ℕ) : ℝ) / (N : ℝ) =
        ((N / p : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      push_cast; ring
    have hfirst : ((N / p : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hp_r, one_mul]
      have := mul_le_mul_of_nonneg_right hdiv_le hp_r.le
      have hEq : (N : ℝ) / (p : ℝ) * (p : ℝ) = (N : ℝ) := div_mul_cancel₀ _ hp_r.ne'
      linarith
    have hsum : 1 / (p : ℝ) + (1 / 256 : ℝ) / (p : ℝ) = (257 / 256 : ℝ) / (p : ℝ) := by ring
    linarith
  rw [h2_8B]
  calc ((Finset.univ.filter fun bits : Fin (8 * B) → Bool =>
            decodeFourZMod p B bits = t).card : ℝ) / (N : ℝ) ^ 4
      ≤ ((N / p + 1 : ℕ) : ℝ) ^ 4 / (N : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right hle_pow (pow_nonneg hN_pos.le 4)
    _ = (((N / p + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 4 := by rw [div_pow]
    _ ≤ ((257 / 256 : ℝ) / (p : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hratio_one 4
    _ = (257 / 256 : ℝ) ^ 4 / (p : ℝ) ^ 4 := by rw [div_pow]
    _ ≤ (102 / 100 : ℝ) / (p : ℝ) ^ 4 := by
        refine div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hp_r.le 4)

/-- Expectation comparison: averaging any nonnegative function `f` over uniform `8 * B` random
bits decoded by `decodeFourZMod` is at most `(102 / 100)` times its average over `((ZMod p)²)²`. -/
theorem avg_decodeFourZMod_le (p B : ℕ) [Fact p.Prime] (hB : Nat.clog 2 p + 4 ≤ B)
    (f : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ℝ) (hf_nn : ∀ t, 0 ≤ f t) :
    (∑ bits : Fin (8 * B) → Bool,
        ((uniformOfFintype (Fin (8 * B) → Bool) bits).toReal) *
          f (decodeFourZMod p B bits)) ≤
      (102 / 100 : ℝ) *
        ((∑ t : (ZMod p × ZMod p) × (ZMod p × ZMod p), f t) / (p : ℝ) ^ 4) := by
  have hunif : ∀ bits : Fin (8 * B) → Bool,
      (uniformOfFintype (Fin (8 * B) → Bool) bits).toReal = 1 / (2 : ℝ) ^ (8 * B) := by
    intro bits
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
    congr 1
    simp [Fintype.card_bool, Fintype.card_fin]
  simp_rw [hunif]
  rw [← Finset.mul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (8 * B) → Bool)))
    (t := (Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))))
    (g := decodeFourZMod p B) (fun _ _ => Finset.mem_univ _)
    (fun bits => f (decodeFourZMod p B bits))
  rw [← hfib, Finset.mul_sum]
  have hterm : ∀ t : (ZMod p × ZMod p) × (ZMod p × ZMod p),
      (1 / (2 : ℝ) ^ (8 * B)) *
          (∑ bits ∈ Finset.univ.filter (fun b => decodeFourZMod p B b = t),
            f (decodeFourZMod p B bits)) ≤
        (102 / 100 : ℝ) * (f t / (p : ℝ) ^ 4) := fun t => by
    have hconst : (∑ bits ∈ Finset.univ.filter (fun b => decodeFourZMod p B b = t),
        f (decodeFourZMod p B bits)) =
        ((Finset.univ.filter (fun b => decodeFourZMod p B b = t)).card : ℝ) * f t := by
      calc _ = ∑ _bits ∈ Finset.univ.filter (fun b => decodeFourZMod p B b = t), f t :=
              Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hrat := decodeFourZMod_fiber_ratio_le p B hB t
    calc (1 / (2 : ℝ) ^ (8 * B)) *
            (((Finset.univ.filter (fun b => decodeFourZMod p B b = t)).card : ℝ) * f t)
        = (((Finset.univ.filter (fun b => decodeFourZMod p B b = t)).card : ℝ) /
            (2 : ℝ) ^ (8 * B)) * f t := by ring
      _ ≤ ((102 / 100 : ℝ) / (p : ℝ) ^ 4) * f t := mul_le_mul_of_nonneg_right hrat (hf_nn t)
      _ = (102 / 100 : ℝ) * (f t / (p : ℝ) ^ 4) := by ring
  calc _ ≤ ∑ t : (ZMod p × ZMod p) × (ZMod p × ZMod p), (102 / 100 : ℝ) * (f t / (p : ℝ) ^ 4) :=
          Finset.sum_le_sum fun t _ => hterm t
    _ = (102 / 100 : ℝ) *
          ((∑ t : (ZMod p × ZMod p) × (ZMod p × ZMod p), f t) / (p : ℝ) ^ 4) := by
          rw [← Finset.mul_sum, Finset.sum_div]

/-! ### One-Round Parallel Von Neumann Extractor `vnExtractTree` -/

private noncomputable def extractFrom (m M : ℕ) (G : Finset (Fin m)) (ans : Fin (2 * m) → Bool) :
    Option (Fin M → Bool) :=
  if hG : M ≤ G.card then
    let eG : Fin G.card ≃o G := G.orderIsoOfFin rfl
    some (fun j : Fin M => ans ⟨2 * (eG (Fin.castLE hG j)).1.val, by omega⟩)
  else none

/-- Extract `M` unbiased bits from `n / 2` pairs of noisy Boolean replies via the von Neumann rule:
keep the first `M` discordant pairs `(b_{2k} ≠ b_{2k+1})` and output `b_{2k}` for each. -/
private noncomputable def vnExtract (m M : ℕ) (ans : Fin (2 * m) → Bool) :
    Option (Fin M → Bool) := by
  classical
  exact extractFrom m M
    (Finset.univ.filter fun k : Fin m =>
      ans ⟨2 * k.val, by omega⟩ ≠ ans ⟨2 * k.val + 1, by omega⟩) ans

private noncomputable def flipPairOf (m M : ℕ) (bits₁ bits₂ : Fin M → Bool) (G : Finset (Fin m))
    (k : Fin m) : Bool := by
  classical
  exact if hG : M ≤ G.card then
    let eG : Fin G.card ≃o G := G.orderIsoOfFin rfl
    if hk : k ∈ G then
      let pos : Fin G.card := eG.symm ⟨k, hk⟩
      if hj : pos.val < M then xor (bits₁ ⟨pos.val, hj⟩) (bits₂ ⟨pos.val, hj⟩) else false
    else false
  else false

private theorem flipPairOf_apply {m M : ℕ} (bits₁ bits₂ : Fin M → Bool) (G : Finset (Fin m))
    (hG : M ≤ G.card) (j : Fin M) :
    flipPairOf m M bits₁ bits₂ G ((G.orderIsoOfFin rfl (Fin.castLE hG j)).1) =
      xor (bits₁ j) (bits₂ j) := by
  classical
  have hk : ((G.orderIsoOfFin rfl (Fin.castLE hG j)).1) ∈ G := (G.orderIsoOfFin rfl _).2
  have hpos : (G.orderIsoOfFin rfl).symm ⟨(G.orderIsoOfFin rfl (Fin.castLE hG j)).1, hk⟩ =
      Fin.castLE hG j := (G.orderIsoOfFin rfl).symm_apply_apply (Fin.castLE hG j)
  unfold flipPairOf
  simp only [hG, dite_true, hk, hpos, Fin.val_castLE, j.isLt, Fin.eta]

/-- One-round deterministic PNCT making `2 * (n / 2)` parallel comparisons of `(0, 1)` to extract
`M` unbiased random bits under the random noise model. -/
noncomputable def vnExtractTree {n : ℕ} (h2 : 2 ≤ n) (M : ℕ) :
    ParallelDecisionTree (CompQuery n) (Option (Fin M → Bool)) :=
  let q₀ : CompQuery n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  .node (2 * (n / 2)) (fun _ => q₀) (fun ans => .leaf (vnExtract (n / 2) M ans))

theorem rounds_vnExtractTree {n : ℕ} (h2 : 2 ≤ n) (M : ℕ) :
    (vnExtractTree h2 M).rounds = 1 := by
  simp [vnExtractTree, ParallelDecisionTree.rounds_node]

theorem queries_vnExtractTree {n : ℕ} (h2 : 2 ≤ n) (M : ℕ) :
    (vnExtractTree h2 M).queries = 2 * (n / 2) := by
  simp [vnExtractTree, ParallelDecisionTree.queries_node]

private theorem vnExtract_pair_symmetry {n : ℕ} (h2 : 2 ≤ n) (M : ℕ) (ε : ℝ)
    (x : CompQuery n → Bool) (bits₁ bits₂ : Fin M → Bool) :
    (vnExtractTree h2 M).evalRandom ε x (some bits₁) =
      (vnExtractTree h2 M).evalRandom ε x (some bits₂) := by
  classical
  let m : ℕ := n / 2
  let q₀ : CompQuery n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let b₀ : Bool := x q₀
  let Gof : (Fin (2 * m) → Bool) → Finset (Fin m) := fun η =>
    Finset.univ.filter fun k : Fin m =>
      η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩
  have hG_xor : ∀ η : Fin (2 * m) → Bool,
      (Finset.univ.filter fun k : Fin m =>
        xor b₀ (η ⟨2 * k.val, by omega⟩) ≠ xor b₀ (η ⟨2 * k.val + 1, by omega⟩)) = Gof η := by
    intro η
    ext k
    simp only [Gof, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    cases b₀ <;> cases η ⟨2 * k.val, by omega⟩ <;> cases η ⟨2 * k.val + 1, by omega⟩ <;> decide
  have hvn_eq : ∀ η : Fin (2 * m) → Bool,
      vnExtract m M (fun u => xor b₀ (η u)) = extractFrom m M (Gof η) (fun u => xor b₀ (η u)) := by
    intro η; unfold vnExtract; rw [hG_xor η]
  let flipPair (η : Fin (2 * m) → Bool) (k : Fin m) : Bool :=
    flipPairOf m M bits₁ bits₂ (Gof η) k
  let swap (η : Fin (2 * m) → Bool) : Fin (2 * m) → Bool := fun u =>
    let k : Fin m := ⟨u.val / 2, by omega⟩
    if flipPair η k = true then
      if u.val % 2 = 0 then η ⟨2 * k.val + 1, by omega⟩
      else η ⟨2 * k.val, by omega⟩
    else η u
  have hswap_even : ∀ (η : Fin (2 * m) → Bool) (k : Fin m),
      swap η ⟨2 * k.val, by omega⟩ =
        if flipPair η k = true then η ⟨2 * k.val + 1, by omega⟩ else η ⟨2 * k.val, by omega⟩ := by
    intro η k
    have hk : (2 * k.val) / 2 = k.val := by omega
    have hmod : (2 * k.val) % 2 = 0 := by omega
    simp only [swap, hk, hmod, ite_true]
  have hswap_odd : ∀ (η : Fin (2 * m) → Bool) (k : Fin m),
      swap η ⟨2 * k.val + 1, by omega⟩ =
        if flipPair η k = true then η ⟨2 * k.val, by omega⟩ else η ⟨2 * k.val + 1, by omega⟩ := by
    intro η k
    have hk : (2 * k.val + 1) / 2 = k.val := by omega
    have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
    simp only [swap, hk, hmod, ite_false]
  have hG_swap : ∀ η : Fin (2 * m) → Bool, Gof (swap η) = Gof η := by
    intro η
    ext k
    simp only [Gof, Finset.mem_filter, Finset.mem_univ, true_and, hswap_even, hswap_odd]
    by_cases hf : flipPair η k = true
    · simp [hf, ne_comm]
    · simp [hf]
  have hflip_swap : ∀ η k, flipPair (swap η) k = flipPair η k := by
    intro η k
    dsimp only [flipPair]
    rw [hG_swap η]
  have hswap_invol : ∀ η, swap (swap η) = η := by
    intro η
    funext u
    let k : Fin m := ⟨u.val / 2, by omega⟩
    have hfk : flipPair (swap η) k = flipPair η k := hflip_swap η k
    by_cases he : u.val % 2 = 0
    · have hu : u = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hu, hswap_even, hfk]
      by_cases hf : flipPair η k = true
      · simp [hf, hswap_odd]
      · simp [hf, hswap_even]
    · have hu : u = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hu, hswap_odd, hfk]
      by_cases hf : flipPair η k = true
      · simp [hf, hswap_even]
      · simp [hf, hswap_odd]
  have hprob_swap : ∀ η, randomDist (Fin (2 * m)) ε (swap η) = randomDist (Fin (2 * m)) ε η := by
    intro η
    rw [randomDist_apply, randomDist_apply]
    let pairEquiv : Fin (2 * m) ≃ Fin m × Fin 2 :=
      { toFun := fun u => (⟨u.val / 2, by omega⟩, ⟨u.val % 2, Nat.mod_lt _ two_pos⟩)
        invFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        left_inv := fun u => Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨k, r⟩ => Prod.ext (Fin.ext (by dsimp only; omega))
          (Fin.ext (by dsimp only; omega)) }
    have h1 := Fintype.prod_equiv pairEquiv
      (fun u => bernoulliPMF ε (swap η u))
      (fun p => bernoulliPMF ε (swap η (pairEquiv.symm p))) (fun u => by simp)
    have h2 := Fintype.prod_equiv pairEquiv
      (fun u => bernoulliPMF ε (η u))
      (fun p => bernoulliPMF ε (η (pairEquiv.symm p))) (fun u => by simp)
    rw [h1, h2, Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : pairEquiv.symm (k, 0) = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [pairEquiv])
    have h1' : pairEquiv.symm (k, 1) = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [pairEquiv])
    rw [h0, h1', hswap_even, hswap_odd]
    by_cases hf : flipPair η k = true
    · simp [hf, mul_comm]
    · simp [hf]
  have hmaps_gen : ∀ (η : Fin (2 * m) → Bool) (a b : Fin M → Bool),
      (∀ j, xor (bits₁ j) (bits₂ j) = xor (a j) (b j)) →
      vnExtract m M (fun u => xor b₀ (η u)) = some a →
      vnExtract m M (fun u => xor b₀ (swap η u)) = some b := by
    intro η a b hxor hη
    rw [hvn_eq η] at hη
    rw [hvn_eq (swap η), hG_swap η]
    unfold extractFrom at hη ⊢
    split_ifs at hη ⊢ with hG
    simp only [Option.some.injEq] at hη ⊢
    funext j
    let k : Fin m := ((Gof η).orderIsoOfFin rfl (Fin.castLE hG j)).1
    have hk_mem : k ∈ Gof η := ((Gof η).orderIsoOfFin rfl (Fin.castLE hG j)).2
    have hdisc : η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩ :=
      (Finset.mem_filter.mp hk_mem).2
    have hfk : flipPair η k = xor (a j) (b j) := by
      dsimp only [flipPair, k]
      rw [flipPairOf_apply bits₁ bits₂ (Gof η) hG j, hxor j]
    have hval_a : xor (x q₀) (η ⟨2 * k.val, by omega⟩) = a j := congrFun hη j
    change xor (x q₀) (swap η ⟨2 * k.val, by omega⟩) = b j
    rw [hswap_even, hfk]
    generalize x q₀ = c₀ at hval_a ⊢
    generalize η ⟨2 * k.val, by omega⟩ = c₁ at hdisc hval_a ⊢
    generalize η ⟨2 * k.val + 1, by omega⟩ = c₂ at hdisc ⊢
    generalize a j = ca at hval_a ⊢
    generalize b j = cb
    cases c₀ <;> cases c₁ <;> cases c₂ <;> cases ca <;> cases cb <;> simp_all
  have hmaps : ∀ η, vnExtract m M (fun u => xor b₀ (η u)) = some bits₁ →
      vnExtract m M (fun u => xor b₀ (swap η u)) = some bits₂ :=
    fun η => hmaps_gen η bits₁ bits₂ (fun _ => rfl)
  have hmaps_rev : ∀ η, vnExtract m M (fun u => xor b₀ (η u)) = some bits₂ →
      vnExtract m M (fun u => xor b₀ (swap η u)) = some bits₁ :=
    fun η => hmaps_gen η bits₂ bits₁ (fun j => Bool.xor_comm _ _)
  simp only [vnExtractTree, ParallelDecisionTree.evalRandom_node,
    ParallelDecisionTree.evalRandom_leaf, PMF.bind_apply, PMF.pure_apply, tsum_fintype]
  refine Finset.sum_bij (fun η _ => swap η) (fun _ _ => Finset.mem_univ _)
    (fun η₁ _ η₂ _ h => by have := congrArg swap h; rwa [hswap_invol, hswap_invol] at this)
    (fun η _ => ⟨swap η, Finset.mem_univ _, hswap_invol η⟩) ?_
  intro η _
  rw [hprob_swap η]
  congr 1
  by_cases h1 : some bits₁ = vnExtract (n / 2) M (fun i => xor (x q₀) (η i))
  · have h2' : some bits₂ = vnExtract (n / 2) M (fun i => xor (x q₀) (swap η i)) :=
      (hmaps η h1.symm).symm
    rw [ite_eq_left h1, ite_eq_left h2']
  · have h2' : ¬ (some bits₂ = vnExtract (n / 2) M (fun i => xor (x q₀) (swap η i))) := by
      intro hc
      apply h1
      have := hmaps_rev (swap η) hc.symm
      rw [hswap_invol] at this
      exact this.symm
    rw [ite_eq_right h1, ite_eq_right h2']

/-- Pointwise uniformity bound for `vnExtractTree`: every extracted bitstring `bits : Fin M → Bool`
occurs with probability at most `1 / 2 ^ M`. -/
theorem vnExtractTree_some_le {n : ℕ} (h2 : 2 ≤ n) (M : ℕ) (ε : ℝ)
    (x : CompQuery n → Bool) (bits : Fin M → Bool) :
    ((vnExtractTree h2 M).evalRandom ε x (some bits)).toReal ≤ 1 / (2 : ℝ) ^ M := by
  have hsym : ∀ b : Fin M → Bool,
      ((vnExtractTree h2 M).evalRandom ε x (some b)).toReal =
        ((vnExtractTree h2 M).evalRandom ε x (some bits)).toReal :=
    fun b => congrArg ENNReal.toReal (vnExtract_pair_symmetry h2 M ε x b bits)
  have hsum_le : ∑ b : Fin M → Bool, ((vnExtractTree h2 M).evalRandom ε x (some b)).toReal ≤ 1 := by
    have hts := ((vnExtractTree h2 M).evalRandom ε x).tsum_coe
    rw [tsum_fintype] at hts
    have h1 : ∑ o : Option (Fin M → Bool), ((vnExtractTree h2 M).evalRandom ε x o).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    have hle : ∑ b : Fin M → Bool, ((vnExtractTree h2 M).evalRandom ε x (some b)).toReal ≤
        ∑ o : Option (Fin M → Bool), ((vnExtractTree h2 M).evalRandom ε x o).toReal := by
      rw [Fintype.sum_option]
      linarith [ENNReal.toReal_nonneg (a := (vnExtractTree h2 M).evalRandom ε x none)]
    linarith
  have hconst : ∑ b : Fin M → Bool, ((vnExtractTree h2 M).evalRandom ε x (some b)).toReal =
      (2 : ℝ) ^ M * ((vnExtractTree h2 M).evalRandom ε x (some bits)).toReal := by
    rw [Finset.sum_congr rfl fun b _ => hsym b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  rw [hconst] at hsum_le
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
  linarith

private theorem sum_map_mul_real {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((μ.map f) b).toReal * g b = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have h1 : ∀ b : β, ((μ.map f) b).toReal * g b =
      ∑ a : α, if b = f a then (μ a).toReal * g b else 0 := fun b => by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; exact ite_eq_right hne
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem chebyshev_indicator_le {α : Type*} [Fintype α] (μ : PMF α)
    (Z : α → ℝ) (m c : ℝ) (hc : 0 < c) (P : α → Prop) [DecidablePred P]
    (hP : ∀ a, P a → c ≤ |Z a - m|) :
    (∑ a : α, (μ a).toReal * if P a then (1 : ℝ) else 0) ≤
      (∑ a : α, (μ a).toReal * (Z a - m) ^ 2) / c ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hc), Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : P a
  · simp only [ha, ite_true, mul_one]
    have hsq : c ^ 2 ≤ (Z a - m) ^ 2 := by
      rw [← sq_abs (Z a - m)]
      exact pow_le_pow_left₀ hc.le (hP a ha) 2
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  · simp only [ha, ite_false, mul_zero, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Chebyshev bound on the failure probability `Pr[vnExtractTree = none]`: when
`M ≤ ε * (1 - ε) * (n / 2)` (half the expected number of discordant pairs `2 * ε * (1 - ε) * m`),
the failure probability is at most `2 / (ε * (1 - ε) * (n / 2))`. -/
theorem vnExtractTree_none_le {n : ℕ} (h2 : 2 ≤ n) (M : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (x : CompQuery n → Bool)
    (hM : (M : ℝ) ≤ ε * (1 - ε) * ((n / 2 : ℕ) : ℝ)) :
    ((vnExtractTree h2 M).evalRandom ε x none).toReal ≤
      2 / (ε * (1 - ε) * ((n / 2 : ℕ) : ℝ)) := by
  classical
  let m : ℕ := n / 2
  have hm_pos : 0 < m := Nat.div_pos h2 two_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let q_vn : ℝ := 2 * ε * (1 - ε)
  have hq_pos : 0 < q_vn := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hq_le1 : q_vn ≤ 1 := by nlinarith [sq_nonneg (ε - 1 / 2)]
  let pairPMF : PMF (Bool × Bool) :=
    (bernoulliPMF ε).bind fun a => (bernoulliPMF ε).map fun b => (a, b)
  let prodPairs : PMF (Fin m → Bool × Bool) := pi (fun _ : Fin m => pairPMF)
  let toVec : (Fin m → Bool × Bool) → (Fin (2 * m) → Bool) := fun f u =>
    if u.val % 2 = 0 then (f ⟨u.val / 2, by omega⟩).1 else (f ⟨u.val / 2, by omega⟩).2
  let fromVec : (Fin (2 * m) → Bool) → (Fin m → Bool × Bool) := fun η k =>
    (η ⟨2 * k.val, by omega⟩, η ⟨2 * k.val + 1, by omega⟩)
  have hleft : ∀ f, fromVec (toVec f) = f := fun f => by
    funext k
    have h1 : (2 * k.val) % 2 = 0 := by omega
    have d1 : (2 * k.val) / 2 = k.val := by omega
    have d2 : (2 * k.val + 1) / 2 = k.val := by omega
    simp [fromVec, toVec, h1, d1, d2]
  have hright : ∀ η, toVec (fromVec η) = η := fun η => by
    funext u
    dsimp only [toVec, fromVec]
    split_ifs with h
    · congr 1; exact Fin.ext (by dsimp only; omega)
    · congr 1; exact Fin.ext (by dsimp only; omega)
  have hpair_apply : ∀ a b : Bool, pairPMF (a, b) = bernoulliPMF ε a * bernoulliPMF ε b := by
    intro a b
    simp only [pairPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single a]
    · congr 1
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; exact ite_eq_right (fun h => hne (Prod.mk.inj h).2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ hne
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ => ?_)
      exact ite_eq_right (fun h => hne (Prod.mk.inj h).1.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmap_eq : prodPairs.map toVec = randomDist (Fin (2 * m)) ε := by
    ext η
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fromVec η)]
    · rw [ite_eq_left (hright η).symm, randomDist_apply]
      dsimp only [prodPairs]
      rw [pi_apply]
      simp_rw [fromVec, hpair_apply]
      let pairEquiv : Fin (2 * m) ≃ Fin m × Fin 2 :=
        { toFun := fun u => (⟨u.val / 2, by omega⟩, ⟨u.val % 2, Nat.mod_lt _ two_pos⟩)
          invFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
          left_inv := fun u => Fin.ext (by dsimp only; omega)
          right_inv := fun ⟨k, r⟩ => Prod.ext (Fin.ext (by dsimp only; omega))
            (Fin.ext (by dsimp only; omega)) }
      rw [Fintype.prod_equiv pairEquiv (fun u => bernoulliPMF ε (η u))
          (fun p => bernoulliPMF ε (η (pairEquiv.symm p))) (fun u => by simp),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.prod_univ_two]
      have h0 : pairEquiv.symm (k, 0) = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [pairEquiv])
      have h1 : pairEquiv.symm (k, 1) = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [pairEquiv])
      rw [h0, h1]
    · intro f _ hne
      exact ite_eq_right (fun h => hne (by rw [← hleft f, h]))
    · intro h; exact absurd (Finset.mem_univ _) h
  let ind : Bool × Bool → ℝ := fun p => if p.1 ≠ p.2 then 1 else 0
  have hind_mean : ∑ p : Bool × Bool, (pairPMF p).toReal * ind p = q_vn := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ind, ne_eq, not_true_eq_false, ite_false, mul_zero,
      Bool.true_eq_false, not_false_eq_true, ite_true, mul_one, Bool.false_eq_true, zero_add,
      add_zero, hpair_apply, ENNReal.toReal_mul, bernoulliPMF_apply_true hε0.le hε1.le,
      bernoulliPMF_apply_false hε0.le hε1.le, q_vn]
    ring
  have hind_var : ∑ p : Bool × Bool, (pairPMF p).toReal * (ind p - q_vn) ^ 2 ≤ q_vn := by
    have hts := pairPMF.tsum_coe
    rw [tsum_fintype] at hts
    have hsum1 : ∑ p : Bool × Bool, (pairPMF p).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    have hsq : ∀ p, (ind p - q_vn) ^ 2 = ind p * (1 - 2 * q_vn) + q_vn ^ 2 := fun p => by
      dsimp only [ind]; split_ifs <;> ring
    simp_rw [hsq, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hind_mean,
      hsum1, one_mul]
    nlinarith
  have hvar :
      (∑ f : Fin m → Bool × Bool, (prodPairs f).toReal *
        ((∑ k : Fin m, ind (f k)) - (m : ℝ) * q_vn) ^ 2) ≤ (m : ℝ) * q_vn := by
    have hrew : ∀ f : Fin m → Bool × Bool,
        (∑ k : Fin m, ind (f k)) - (m : ℝ) * q_vn = ∑ k : Fin m, (ind (f k) - q_vn) := fun f => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hrew]
    rw [sum_pi_sq_sum_sub (fun _ : Fin m => pairPMF) Finset.univ (fun _ => ind) (fun _ => q_vn)
      (fun _ _ => hind_mean)]
    calc ∑ _k : Fin m, ∑ p : Bool × Bool, (pairPMF p).toReal * (ind p - q_vn) ^ 2
        ≤ ∑ _k : Fin m, q_vn := Finset.sum_le_sum fun _ _ => hind_var
      _ = (m : ℝ) * q_vn := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let q₀ : CompQuery n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let b₀ : Bool := x q₀
  have hnone_eq :
      ((vnExtractTree h2 M).evalRandom ε x none).toReal =
        ∑ f : Fin m → Bool × Bool, (prodPairs f).toReal *
          if (Finset.univ.filter fun k : Fin m => (f k).1 ≠ (f k).2).card < M then (1 : ℝ)
          else 0 := by
    have h1 : (vnExtractTree h2 M).evalRandom ε x none =
        ∑ η : Fin (2 * m) → Bool,
          randomDist (Fin (2 * m)) ε η *
            if none = vnExtract m M (fun u => xor b₀ (η u)) then 1 else 0 := by
      simp [vnExtractTree, ParallelDecisionTree.evalRandom_node,
        ParallelDecisionTree.evalRandom_leaf, PMF.bind_apply, PMF.pure_apply, tsum_fintype, q₀,
        b₀, m]
    rw [h1, ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    have h2' : ∑ η : Fin (2 * m) → Bool,
          (randomDist (Fin (2 * m)) ε η *
            if none = vnExtract m M (fun u => xor b₀ (η u)) then 1 else 0).toReal =
        ∑ η : Fin (2 * m) → Bool, (randomDist (Fin (2 * m)) ε η).toReal *
          if (Finset.univ.filter fun k : Fin m =>
              η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩).card < M then (1 : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun η _ => ?_
      have hG_xor : (Finset.univ.filter fun k : Fin m =>
          xor b₀ (η ⟨2 * k.val, by omega⟩) ≠ xor b₀ (η ⟨2 * k.val + 1, by omega⟩)) =
          Finset.univ.filter fun k : Fin m =>
            η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        cases b₀ <;> cases η ⟨2 * k.val, by omega⟩ <;> cases η ⟨2 * k.val + 1, by omega⟩ <;> decide
      unfold vnExtract
      rw [hG_xor]
      unfold extractFrom
      by_cases hlt : (Finset.univ.filter fun k : Fin m =>
          η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩).card < M
      · have hnot : ¬ M ≤ (Finset.univ.filter fun k : Fin m =>
            η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩).card := not_le.mpr hlt
        simp [hlt, hnot]
      · have hge : M ≤ (Finset.univ.filter fun k : Fin m =>
            η ⟨2 * k.val, by omega⟩ ≠ η ⟨2 * k.val + 1, by omega⟩).card := not_lt.mp hlt
        simp [hlt, hge]
    rw [h2', ← hmap_eq, sum_map_mul_real]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    have hfeq : (Finset.univ.filter fun k : Fin m =>
        toVec f ⟨2 * k.val, by omega⟩ ≠ toVec f ⟨2 * k.val + 1, by omega⟩) =
        Finset.univ.filter fun k : Fin m => (f k).1 ≠ (f k).2 := by
      ext k
      have h1' : toVec f ⟨2 * k.val, by omega⟩ = (f k).1 := by
        have := congrFun (hleft f) k; exact congrArg Prod.fst this
      have h2'' : toVec f ⟨2 * k.val + 1, by omega⟩ = (f k).2 := by
        have := congrFun (hleft f) k; exact congrArg Prod.snd this
      simp [h1', h2'']
    rw [hfeq]
  rw [hnone_eq]
  have hc_pos : 0 < (m : ℝ) * q_vn / 2 := by positivity
  have hcheb := chebyshev_indicator_le prodPairs (fun f => ∑ k : Fin m, ind (f k))
    ((m : ℝ) * q_vn) ((m : ℝ) * q_vn / 2) hc_pos
    (fun f => (Finset.univ.filter fun k : Fin m => (f k).1 ≠ (f k).2).card < M)
    (fun f hf => by
      have hsum_eq : ∑ k : Fin m, ind (f k) =
          ((Finset.univ.filter fun k : Fin m => (f k).1 ≠ (f k).2).card : ℝ) := by
        dsimp only [ind]
        rw [Finset.sum_boole]
      rw [hsum_eq]
      have hlt_r :
          ((Finset.univ.filter fun k : Fin m => (f k).1 ≠ (f k).2).card : ℝ) < (M : ℝ) := by
        exact_mod_cast hf
      have hhalf : (M : ℝ) ≤ (m : ℝ) * q_vn / 2 := by
        dsimp only [q_vn, m]
        linarith
      rw [le_abs]
      right
      linarith)
  calc _ ≤ (∑ f : Fin m → Bool × Bool, (prodPairs f).toReal *
            ((∑ k : Fin m, ind (f k)) - (m : ℝ) * q_vn) ^ 2) / ((m : ℝ) * q_vn / 2) ^ 2 := hcheb
    _ ≤ ((m : ℝ) * q_vn) / ((m : ℝ) * q_vn / 2) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 2 / (ε * (1 - ε) * (m : ℝ)) := by
        have h1m : 1 - ε ≠ 0 := by linarith
        dsimp only [q_vn]
        field_simp [hε0.ne', h1m, hm_r.ne']

end Papers.toc_v006a006
