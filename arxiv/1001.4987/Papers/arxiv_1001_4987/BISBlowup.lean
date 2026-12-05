module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.APReduction
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `#BIS` blowup counting bounds and propagation helpers

This module collects the rounding lemma, binary power-of-two polynomial-time helpers, monotone
pin-propagation fixed-point theorem, and `M`-blowup `#BIS` counting bounds used in the `#IM-conj`
and hypergraph reductions.

## Main results

* `Papers.arxiv_1001_4987.ApproxExp.of_add_err_div`
* `Papers.arxiv_1001_4987.hasPolyBitLength_numBIS`
* `Papers.arxiv_1001_4987.numBIS_blowup_bounds`
* `Papers.arxiv_1001_4987.blowup_err_bound`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Rounding lemma with small additive error and basic bit-length helpers -/

/-- Rounding lemma for near-exact AP-reductions with tiny additive error: if `K ≥ 1`, `c ≥ 1`,
`K * c ≤ g ≤ K * c + E`, `E * (16 * p) ≤ K`, and `ApproxExp g (16 * p) Y'`, then
`(2 * Y' + K) / (2 * K)` satisfies `ApproxExp c p`. -/
theorem ApproxExp.of_add_err_div {K c g E p Y' : ℕ} (hK : 1 ≤ K) (hc : 1 ≤ c) (hp : 0 < p)
    (hlo : K * c ≤ g) (hhi : g ≤ K * c + E) (hE : E * (16 * p) ≤ K)
    (hY' : ApproxExp g (16 * p) Y') :
    ApproxExp c p ((2 * Y' + K) / (2 * K)) := by
  set q := (2 * Y' + K) / (2 * K)
  set r := (2 * Y' + K) % (2 * K)
  have hdiv : 2 * K * q + r = 2 * Y' + K := Nat.div_add_mod (2 * Y' + K) (2 * K)
  have hr_lt : r < 2 * K := Nat.mod_lt _ (by omega)
  set u : ℝ := 1 / (p : ℝ)
  set x : ℝ := 1 / ((16 * p : ℕ) : ℝ)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hu_pos : 0 < u := div_pos zero_lt_one hpR
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]; rw [div_le_one hpR]; exact_mod_cast hp
  have hx_eq : x = u / 16 := by dsimp only [x, u]; push_cast; ring
  have hx_pos : 0 < x := by linarith
  have hx_le : x ≤ 1 / 16 := by linarith
  have hexp_neg_x : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_x : Real.exp x ≤ 1 + 2 * x := by
    have h1 : (1 - x) * Real.exp x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hexp_neg_x (Real.exp_pos x).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    nlinarith
  have hexp_u : 1 + u / 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_neg_u : Real.exp (-u) ≤ 1 - u / 2 := by
    have h1 : Real.exp (-u) * (1 + u) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    have h2 : 1 ≤ (1 - u / 2) * (1 + u) := by nlinarith
    nlinarith
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hER : (E : ℝ) ≤ (K : ℝ) * x := by
    have h1 : (E : ℝ) * ((16 * p : ℕ) : ℝ) ≤ K := by exact_mod_cast hE
    have hpos : (0 : ℝ) < ((16 * p : ℕ) : ℝ) := by positivity
    rw [show x = 1 / ((16 * p : ℕ) : ℝ) from rfl, mul_one_div, le_div_iff₀ hpos]
    exact h1
  have hg_lo : (K : ℝ) * c ≤ g := by exact_mod_cast hlo
  have hg_hi : (g : ℝ) ≤ (K : ℝ) * c * (1 + x) := by
    have h1 : (g : ℝ) ≤ (K : ℝ) * c + E := by exact_mod_cast hhi
    nlinarith
  obtain ⟨hYlo, hYhi⟩ := hY'
  have hY_lo' : (1 - x) * ((K : ℝ) * c) ≤ Y' := by
    have h1 : (1 - x) * (g : ℝ) ≤ Real.exp (-x) * g :=
      mul_le_mul_of_nonneg_right hexp_neg_x (Nat.cast_nonneg _)
    nlinarith
  have hY_hi' : (Y' : ℝ) ≤ (1 + 4 * x) * ((K : ℝ) * c) := by
    have h1 : Real.exp x * (g : ℝ) ≤ (1 + 2 * x) * g :=
      mul_le_mul_of_nonneg_right hexp_x (Nat.cast_nonneg _)
    have h2 : (1 + 2 * x) * (1 + x) ≤ 1 + 4 * x := by nlinarith
    have h3 : (1 + 2 * x) * (g : ℝ) ≤ (1 + 2 * x) * ((K : ℝ) * c * (1 + x)) :=
      mul_le_mul_of_nonneg_left hg_hi (by linarith)
    nlinarith
  have hdivR : 2 * (K : ℝ) * q + r = 2 * Y' + K := by exact_mod_cast hdiv
  have hrR_lt : (r : ℝ) < 2 * K := by exact_mod_cast hr_lt
  have hrR_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  by_cases hsmall : (c : ℝ) * x < 1 / 8
  · have hcx : (K : ℝ) * (2 * c * x) < K := by nlinarith [hsmall, hKR]
    have hlt_lo : 2 * (K : ℝ) * c < 2 * Y' + K := by linarith [hY_lo', hcx]
    have h8 : (K : ℝ) * (8 * c * x) < K := by nlinarith [hsmall, hKR]
    have hlt_hi : 2 * (Y' : ℝ) + K < 2 * K * (c + 1) := by linarith [hY_hi', h8]
    have hq_eq : q = c := by
      have h1 : 2 * K * c < 2 * Y' + K := by exact_mod_cast hlt_lo
      have h2 : 2 * Y' + K < 2 * K * (c + 1) := by exact_mod_cast hlt_hi
      have hq_lo : c ≤ q :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr (by linarith only [h1])
      have hq_hi : q < c + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * K)).mpr (by linarith only [h2])
      omega
    rw [hq_eq]
    exact ApproxExp.of_eq rfl
  · push Not at hsmall
    have hhalf : (1 : ℝ) / 2 ≤ (u / 4) * c := by
      have h1 : (1 : ℝ) / 8 ≤ (u / 16) * c := by rw [← hx_eq]; linarith only [hsmall]
      linarith only [h1]
    have hKhalf : (K : ℝ) ≤ (u / 2) * ((K : ℝ) * c) := by
      have h1 : (K : ℝ) * (1 / 2) ≤ (K : ℝ) * ((u / 4) * c) :=
        mul_le_mul_of_nonneg_left hhalf hKR.le
      linarith only [h1]
    have hYlo'' : (1 - u / 16) * ((K : ℝ) * c) ≤ Y' := by
      have h1 : (1 - x) * ((K : ℝ) * c) = (1 - u / 16) * ((K : ℝ) * c) := by rw [hx_eq]
      linarith only [hY_lo', h1]
    have hYhi'' : (Y' : ℝ) ≤ (1 + u / 4) * ((K : ℝ) * c) := by
      have h1 : (1 + 4 * x) * ((K : ℝ) * c) = (1 + u / 4) * ((K : ℝ) * c) := by rw [hx_eq]; ring
      linarith only [hY_hi', h1]
    have hKc_nn : (0 : ℝ) ≤ (K : ℝ) * c := by positivity
    have huKc_nn : (0 : ℝ) ≤ u * ((K : ℝ) * c) := mul_nonneg hu_pos.le hKc_nn
    constructor
    · have hq_lo : (1 - u / 2) * (c : ℝ) ≤ q := by
        have hmul : (K : ℝ) * ((1 - u / 2) * c) ≤ (K : ℝ) * q := by
          linarith only [hdivR, hrR_lt, hYlo'', hKhalf, huKc_nn]
        exact le_of_mul_le_mul_left hmul hKR
      exact (mul_le_mul_of_nonneg_right hexp_neg_u (Nat.cast_nonneg c)).trans hq_lo
    · have hq_hi : (q : ℝ) ≤ (1 + u / 2) * c := by
        have hmul : (K : ℝ) * q ≤ (K : ℝ) * ((1 + u / 2) * c) := by
          linarith only [hdivR, hrR_nn, hYhi'', hKhalf, huKc_nn]
        exact le_of_mul_le_mul_left hmul hKR
      exact hq_hi.trans (mul_le_mul_of_nonneg_right hexp_u (Nat.cast_nonneg c))

/-- `#BIS` has polynomial bit length. -/
theorem hasPolyBitLength_numBIS : HasPolyBitLength encBipartite numBIS := by
  refine ⟨fun G => G.leftVars + G.rightVars + 1, ?_, fun G => ?_⟩
  · exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (encBipartite_leftVars_polyTime ComputableInPolyTime.id')
        (encBipartite_rightVars_polyTime ComputableInPolyTime.id'))
      (.const 1)
  · classical
    by_cases hv : G.Valid
    · rw [numBIS_of_valid hv, length_encNat_eq_size]
      have hcard :
          (((Finset.range G.leftVars).powerset ×ˢ (Finset.range G.rightVars).powerset).filter
            fun ST => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)).card ≤
          2 ^ (G.leftVars + G.rightVars) := by
        calc _ ≤ ((Finset.range G.leftVars).powerset ×ˢ
              (Finset.range G.rightVars).powerset).card := Finset.card_filter_le _ _
          _ = 2 ^ G.leftVars * 2 ^ G.rightVars := by
              rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset,
                Finset.card_range, Finset.card_range]
          _ = 2 ^ (G.leftVars + G.rightVars) := (pow_add 2 _ _).symm
      exact Nat.size_le.mpr (lt_of_le_of_lt hcard (by
        have hpos : 0 < 2 ^ (G.leftVars + G.rightVars) := by positivity
        rw [pow_succ]; omega))
    · rw [numBIS_of_not_valid hv, length_encNat_eq_size]
      simp

/-- `ofBits (List.replicate m true) = 2 ^ m - 1`. -/
theorem ofBits_replicate_true (m : ℕ) : ofBits (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => simp [ofBits]
  | succ m ih =>
    rw [List.replicate_succ, ofBits, List.foldr_cons, ← ofBits, ih, Nat.bit_val]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    simp; omega

/-- `ofBits (List.replicate m false ++ [true]) = 2 ^ m`. -/
theorem ofBits_pow2 (m : ℕ) : ofBits (List.replicate m false ++ [true]) = 2 ^ m := by
  induction m with
  | zero => simp [ofBits]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ofBits, List.foldr_cons, ← ofBits, ih, Nat.bit_val,
      pow_succ]
    simp; omega

/-- `fun m => 2 ^ m - 1` is computable in polynomial time from unary `m` to binary `ℕ`. -/
theorem computableInPolyTime_pow2SubOne :
    ComputableInPolyTime (fun m : ℕ => 2 ^ m - 1) encUnary encNat := by
  have hrep : ComputableInPolyTime (fun m : ℕ => List.replicate m true) encUnary encBits :=
    ComputableInPolyTime.bitsReplicate true
  exact (ComputableInPolyTime.bitsToNat.comp hrep).of_enc_eq fun m => by
    simp only [Function.comp_apply, ofBits_replicate_true]

/-- `fun m => 2 ^ m` is computable in polynomial time from unary `m` to binary `ℕ`. -/
theorem computableInPolyTime_pow2 :
    ComputableInPolyTime (fun m : ℕ => 2 ^ m) encUnary encNat := by
  have hrep : ComputableInPolyTime (fun m : ℕ => List.replicate m false ++ [true])
      encUnary encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsReplicate false) (.const [true])
  exact (ComputableInPolyTime.bitsToNat.comp hrep).of_enc_eq fun m => by
    simp only [Function.comp_apply, ofBits_pow2]

/-- `fun (m, n) => (2 ^ m - 1) ^ n` is computable in polynomial time from unary `(m, n)`. -/
theorem computableInPolyTime_pow2SubOne_pow :
    ComputableInPolyTime (fun p : ℕ × ℕ => (2 ^ p.1 - 1) ^ p.2)
      (encPair encUnary encUnary) encNat := by
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ p.1 - 1)
      (encPair encUnary encUnary) encNat :=
    computableInPolyTime_pow2SubOne.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hrep : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.2 (2 ^ p.1 - 1))
      (encPair encUnary encUnary) (encList encNat) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.snd encUnary encUnary) hbase
  exact (computableInPolyTime_listProd.comp hrep).of_enc_eq fun p => by
    simp only [Function.comp_apply, List.prod_replicate]

/-- `List.range` from unary `ℕ` to binary `List ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_rangeNat :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have hm := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
    ComputableInPolyTime.range
  exact hm.of_enc_eq fun n => by simp

/-! ### `#IM-conj ≤_AP #BIS` -/

section IMToBIS

/-- One forward propagation step for `1`-forced variables along directed edges `edges`. -/
@[expose] def propStep1 (edges : List (ℕ × ℕ)) (f : List Bool) : List Bool :=
  (List.range f.length).map fun v =>
    f.getD v false || edges.any fun e => decide (e.2 = v) && f.getD e.1 false

/-- One backward propagation step for `0`-forced variables along directed edges `edges`. -/
@[expose] def propStep0 (edges : List (ℕ × ℕ)) (f : List Bool) : List Bool :=
  (List.range f.length).map fun u =>
    f.getD u false || edges.any fun e => decide (e.1 = u) && f.getD e.2 false

@[simp]
theorem length_propStep1 (edges : List (ℕ × ℕ)) (f : List Bool) :
    (propStep1 edges f).length = f.length := by
  simp [propStep1]

@[simp]
theorem length_propStep0 (edges : List (ℕ × ℕ)) (f : List Bool) :
    (propStep0 edges f).length = f.length := by
  simp [propStep0]

theorem getD_propStep1 (edges : List (ℕ × ℕ)) (f : List Bool) {v : ℕ}
    (hv : v < f.length) :
    (propStep1 edges f).getD v false =
      (f.getD v false || edges.any fun e => decide (e.2 = v) && f.getD e.1 false) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv])]
  simp [propStep1, hv]

theorem getD_propStep0 (edges : List (ℕ × ℕ)) (f : List Bool) {u : ℕ}
    (hu : u < f.length) :
    (propStep0 edges f).getD u false =
      (f.getD u false || edges.any fun e => decide (e.1 = u) && f.getD e.2 false) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hu])]
  simp [propStep0, hu]

theorem propStep1_mono (edges : List (ℕ × ℕ)) (f : List Bool) (v : ℕ) :
    f.getD v false = true → (propStep1 edges f).getD v false = true := by
  intro h
  by_cases hv : v < f.length
  · rw [getD_propStep1 edges f hv, h]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; simp at h

theorem propStep0_mono (edges : List (ℕ × ℕ)) (f : List Bool) (u : ℕ) :
    f.getD u false = true → (propStep0 edges f).getD u false = true := by
  intro h
  by_cases hu : u < f.length
  · rw [getD_propStep0 edges f hu, h]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; simp at h

theorem iterate_fixedPoint_of_mono {N : ℕ} (step : List Bool → List Bool)
    (hlen : ∀ f, (step f).length = f.length)
    (hmono : ∀ f i, f.getD i false = true → (step f).getD i false = true) :
    ∀ (f : List Bool), f.length = N → step (step^[N] f) = step^[N] f := by
  have hlen_it : ∀ k f, (step^[k] f).length = f.length := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih => intro f; rw [Function.iterate_succ_apply', hlen, ih]
  have hcnt_le : ∀ f : List Bool, f.count true ≤ f.length := fun f => List.count_le_length
  have hcnt_lt : ∀ f, step f ≠ f → f.count true < (step f).count true := by
    intro f hne
    have hdiff : ∃ i < f.length, f.getD i false = false ∧ (step f).getD i false = true := by
      by_contra hall
      push Not at hall
      apply hne
      refine List.ext_getElem (hlen f) fun i hi1 hi2 => ?_
      have h1 : (step f).getD i false = (step f)[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
      have h2 : f.getD i false = f[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
      rw [← h1, ← h2]
      cases hfi : f.getD i false
      · exact Bool.eq_false_iff.mpr (hall i hi2 hfi)
      · exact hmono f i hfi
    obtain ⟨i₀, hi₀, hf0, hs0⟩ := hdiff
    have hcount_eq : ∀ l : List Bool,
        l.count true = (Finset.univ.filter fun j : Fin l.length => l[j.val] = true).card := by
      intro l
      induction l with
      | nil => simp
      | cons b tl ih =>
        rw [List.count_cons, ih]
        simp only [List.length_cons, Fin.card_filter_univ_succ]
        cases b <;> simp [Nat.add_comm]
    rw [hcount_eq f, hcount_eq (step f)]
    let e : Fin f.length ≃ Fin (step f).length := finCongr (hlen f).symm
    have hsub : (Finset.univ.filter fun j : Fin f.length => f[j.val] = true).image e ⊂
        (Finset.univ.filter fun j : Fin (step f).length => (step f)[j.val] = true) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨⟨i₀, (hlen f).symm ▸ hi₀⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ((hlen f).symm ▸ hi₀)] at hs0
          exact hs0
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro j hj heq
          have hj_eq : j.val = i₀ := by simpa [e] using congrArg Fin.val heq
          have : f.getD j.val false = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; exact hj
          rw [hj_eq, hf0] at this; simp at this
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have h1 : f.getD k.val false = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]; exact hk
        have h2 := hmono f k.val h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ((hlen f).symm ▸ k.2)] at h2
        exact h2
    have hlt := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injective _ e.injective] at hlt
  have hfixed_persist : ∀ k g, step g = g → step (step^[k] g) = step^[k] g := by
    intro k g hg
    induction k with
    | zero => exact hg
    | succ k ih => rw [Function.iterate_succ_apply, hg]; exact ih
  intro f hfN
  by_contra hne
  have hstrict : ∀ k ≤ N, (step^[k] f).count true ≥ f.count true + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hne_k : step (step^[k] f) ≠ step^[k] f := by
        intro heq
        have hN := hfixed_persist (N - k) (step^[k] f) heq
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at hN
        exact hne hN
      have hlt := hcnt_lt (step^[k] f) hne_k
      rw [Function.iterate_succ_apply']
      have := ih (by omega)
      omega
  have h1 := hstrict N le_rfl
  have hneN := hcnt_lt (step^[N] f) hne
  have hleN := hcnt_le (step (step^[N] f))
  rw [hlen, hlen_it, hfN] at hleN
  omega

theorem computableInPolyTime_propStep1 :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => propStep1 p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encBits) encBits := by
  let encE := encList (encPair encNat encNat)
  have hlen : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => p.2.length)
      (encPair encE encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encE encBits)
  have hrng : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => List.range p.2.length)
      (encPair encE encBits) (encList encNat) :=
    computableInPolyTime_rangeNat.comp hlen
  have hbody : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List Bool) × ℕ =>
        q.1.2.getD q.2 false || q.1.1.any fun e => decide (e.2 = q.2) && q.1.2.getD e.1 false)
      (encPair (encPair encE encBits) encNat) encBool := by
    have hf : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.1.2)
        (encPair (encPair encE encBits) encNat) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp
        ((ComputableInPolyTime.snd encE encBits).comp (ComputableInPolyTime.fst _ _))
    have he : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.1.1)
        (encPair (encPair encE encBits) encNat) encE :=
      (ComputableInPolyTime.fst encE encBits).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.2)
        (encPair (encPair encE encBits) encNat) encNat :=
      ComputableInPolyTime.snd _ _
    have hget1 : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.1.2.getD q.2 false)
        (encPair (encPair encE encBits) encNat) encBool :=
      ComputableInPolyTime.listGetD_binary false hf hv
    have hany_body : ComputableInPolyTime
        (fun z : ((List (ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ) =>
          decide (z.2.2 = z.1.2) && z.1.1.2.getD z.2.1 false)
        (encPair (encPair (encPair encE encBits) encNat) (encPair encNat encNat)) encBool := by
      have hz_v := hv.comp (ComputableInPolyTime.fst
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have hz_f := hf.comp (ComputableInPolyTime.fst
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have hz_e1 := (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have hz_e2 := (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have heq : ComputableInPolyTime
          (fun z : ((List (ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ) => decide (z.2.2 = z.1.2))
          (encPair (encPair (encPair encE encBits) encNat) (encPair encNat encNat)) encBool :=
        ((ComputableInPolyTime.binary_le' hz_e2 hz_v).bool_and'
          (ComputableInPolyTime.binary_le' hz_v hz_e2)).of_enc_eq fun z => by
            congr 1; simp [Nat.le_antisymm_iff]
      exact heq.bool_and'
        (ComputableInPolyTime.listGetD_binary false hz_f hz_e1)
    have hany : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List Bool) × ℕ =>
          q.1.1.any fun e => decide (e.2 = q.2) && q.1.2.getD e.1 false)
        (encPair (encPair encE encBits) encNat) encBool :=
      ComputableInPolyTime.anyWithInput he hany_body
    exact hget1.bool_or' hany
  exact ComputableInPolyTime.mapToBitsWithInput hrng hbody

theorem computableInPolyTime_propStep0 :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => propStep0 p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encBits) encBits := by
  let encE := encList (encPair encNat encNat)
  have hlen : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => p.2.length)
      (encPair encE encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encE encBits)
  have hrng : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => List.range p.2.length)
      (encPair encE encBits) (encList encNat) :=
    computableInPolyTime_rangeNat.comp hlen
  have hbody : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List Bool) × ℕ =>
        q.1.2.getD q.2 false || q.1.1.any fun e => decide (e.1 = q.2) && q.1.2.getD e.2 false)
      (encPair (encPair encE encBits) encNat) encBool := by
    have hf : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.1.2)
        (encPair (encPair encE encBits) encNat) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp
        ((ComputableInPolyTime.snd encE encBits).comp (ComputableInPolyTime.fst _ _))
    have he : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.1.1)
        (encPair (encPair encE encBits) encNat) encE :=
      (ComputableInPolyTime.fst encE encBits).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.2)
        (encPair (encPair encE encBits) encNat) encNat :=
      ComputableInPolyTime.snd _ _
    have hget1 : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List Bool) × ℕ => q.1.2.getD q.2 false)
        (encPair (encPair encE encBits) encNat) encBool :=
      ComputableInPolyTime.listGetD_binary false hf hv
    have hany_body : ComputableInPolyTime
        (fun z : ((List (ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ) =>
          decide (z.2.1 = z.1.2) && z.1.1.2.getD z.2.2 false)
        (encPair (encPair (encPair encE encBits) encNat) (encPair encNat encNat)) encBool := by
      have hz_v := hv.comp (ComputableInPolyTime.fst
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have hz_f := hf.comp (ComputableInPolyTime.fst
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have hz_e1 := (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have hz_e2 := (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd
        (encPair (encPair encE encBits) encNat) (encPair encNat encNat))
      have heq : ComputableInPolyTime
          (fun z : ((List (ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ) => decide (z.2.1 = z.1.2))
          (encPair (encPair (encPair encE encBits) encNat) (encPair encNat encNat)) encBool :=
        ((ComputableInPolyTime.binary_le' hz_e1 hz_v).bool_and'
          (ComputableInPolyTime.binary_le' hz_v hz_e1)).of_enc_eq fun z => by
            congr 1; simp [Nat.le_antisymm_iff]
      exact heq.bool_and'
        (ComputableInPolyTime.listGetD_binary false hz_f hz_e2)
    have hany : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List Bool) × ℕ =>
          q.1.1.any fun e => decide (e.1 = q.2) && q.1.2.getD e.2 false)
        (encPair (encPair encE encBits) encNat) encBool :=
      ComputableInPolyTime.anyWithInput he hany_body
    exact hget1.bool_or' hany
  exact ComputableInPolyTime.mapToBitsWithInput hrng hbody

/-- Complete `K_{M,M}` edge block between left block `a` and right block `b`. -/
@[expose] def blockEdges (M a b : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun i => (List.range M).map fun j => (a * M + i, b * M + j)

theorem mem_blockEdges {M a b u v : ℕ} :
    (u, v) ∈ blockEdges M a b ↔ ∃ i < M, ∃ j < M, a * M + i = u ∧ b * M + j = v := by
  simp [blockEdges]

theorem computableInPolyTime_blockEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => blockEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encNat) (encList (encPair encNat encNat)) := by
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encNat) encNat) encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encNat) encNat) encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encNat) encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hrng : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => List.range p.1.1)
      (encPair (encPair encUnary encNat) encNat) (encList encNat) :=
    computableInPolyTime_rangeNat.comp hM
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (List.range q.1.1.1).map fun j =>
        (q.1.1.2 * q.1.1.1 + q.2, q.1.2 * q.1.1.1 + j))
      (encPair (encPair (encPair encUnary encNat) encNat) encNat)
      (encList (encPair encNat encNat)) := by
    let encQ := encPair (encPair (encPair encUnary encNat) encNat) encNat
    have hM1 := hM.comp (ComputableInPolyTime.fst (encPair (encPair encUnary encNat) encNat) encNat)
    have hrng1 := computableInPolyTime_rangeNat.comp hM1
    have hpair : ComputableInPolyTime
        (fun z : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          (z.1.1.1.2 * z.1.1.1.1 + z.1.2, z.1.1.2 * z.1.1.1.1 + z.2))
        (encPair encQ encNat)
        (encPair encNat encNat) := by
      have hMb : ComputableInPolyTime (fun z : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1)
          (encPair encQ encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hM1.comp (ComputableInPolyTime.fst encQ encNat))
      have ha2 := (ha.comp (ComputableInPolyTime.fst
        (encPair (encPair encUnary encNat) encNat) encNat)).comp
        (ComputableInPolyTime.fst encQ encNat)
      have hb2 := (hb.comp (ComputableInPolyTime.fst
        (encPair (encPair encUnary encNat) encNat) encNat)).comp
        (ComputableInPolyTime.fst encQ encNat)
      have hi2 := (ComputableInPolyTime.snd
        (encPair (encPair encUnary encNat) encNat) encNat).comp
        (ComputableInPolyTime.fst encQ encNat)
      have hj2 := ComputableInPolyTime.snd encQ encNat
      exact (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' ha2 hMb) hi2).prod
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hb2 hMb) hj2)
    exact ComputableInPolyTime.mapWithInput hrng1 hpair
  exact ComputableInPolyTime.flatMapWithInput hrng hinner

/-- Counting independent sets of the `M`-blowup bipartite graph of a directed implication graph on
`n` vertices `0, ..., n - 1`: exact count of complete independent sets plus upper bound on
incomplete ones. -/
theorem numBIS_blowup_bounds {n M : ℕ} (hn : 1 ≤ n) (hM : 2 * n + 2 ≤ M)
    (freeEdges : List (ℕ × ℕ)) (hfe : ∀ e ∈ freeEdges, e.1 < n ∧ e.2 < n) :
    let G : BipartiteGraph :=
      ⟨n * M, n * M,
        ((List.range n).flatMap fun a => blockEdges M a a) ++
          (freeEdges.flatMap fun e => blockEdges M e.1 e.2)⟩
    let c : ℕ :=
      (Finset.univ.filter fun σ : Fin n → Bool =>
        ∀ e ∈ freeEdges,
          (if h : e.1 < n then σ ⟨e.1, h⟩ else false) = true →
          (if h : e.2 < n then σ ⟨e.2, h⟩ else false) = true).card
    G.Valid ∧
    (2 ^ M - 1) ^ n * c ≤ numBIS G ∧
    numBIS G ≤ (2 ^ M - 1) ^ n * c + n * 2 ^ (n - 1) * 2 ^ (M * (n - 1)) := by
  classical
  intro G c
  have hvalid : G.Valid := by
    intro e he
    rw [List.mem_append] at he
    rcases he with h1 | h2
    · obtain ⟨a, ha, hbe⟩ := List.mem_flatMap.mp h1
      have ha_lt := List.mem_range.mp ha
      obtain ⟨i, hi, j, hj, h1', h2'⟩ := mem_blockEdges.mp hbe
      rw [← h1', ← h2']
      constructor
      · calc a * M + i < a * M + M := by omega
          _ = (a + 1) * M := by ring
          _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
      · calc a * M + j < a * M + M := by omega
          _ = (a + 1) * M := by ring
          _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
    · obtain ⟨ed, hed, hbe⟩ := List.mem_flatMap.mp h2
      obtain ⟨h1', h2'⟩ := hfe ed hed
      obtain ⟨i, hi, j, hj, h3', h4'⟩ := mem_blockEdges.mp hbe
      rw [← h3', ← h4']
      constructor
      · calc ed.1 * M + i < ed.1 * M + M := by omega
          _ = (ed.1 + 1) * M := by ring
          _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
      · calc ed.2 * M + j < ed.2 * M + M := by omega
          _ = (ed.2 + 1) * M := by ring
          _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
  have hM_pos : 0 < M := by omega
  let blk (a : Fin n) (S : Finset ℕ) : Finset (Fin M) :=
    Finset.univ.filter fun i : Fin M => a.val * M + i.val ∈ S
  have hST_mem : ∀ ST : Finset ℕ × Finset ℕ,
      ST ∈ ((Finset.range (n * M)).powerset ×ˢ (Finset.range (n * M)).powerset).filter
        (fun ST => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)) ↔
      ST.1 ⊆ Finset.range (n * M) ∧ ST.2 ⊆ Finset.range (n * M) ∧
      (∀ a : Fin n, ¬ ((blk a ST.1).Nonempty ∧ (blk a ST.2).Nonempty)) ∧
      (∀ e (he : e ∈ freeEdges),
        ¬ ((blk ⟨e.1, (hfe e he).1⟩ ST.1).Nonempty ∧
          (blk ⟨e.2, (hfe e he).2⟩ ST.2).Nonempty)) := by
    intro ST
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · intro h
      refine ⟨fun a ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ?_, fun e he ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ?_⟩
      · have h1 := (Finset.mem_filter.mp hi).2
        have h2 := (Finset.mem_filter.mp hj).2
        have hed : (a.val * M + i.val, a.val * M + j.val) ∈ G.edges :=
          List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨a.val, List.mem_range.mpr a.2, mem_blockEdges.mpr ⟨i.val, i.2, j.val, j.2, rfl, rfl⟩⟩)
        exact h _ hed ⟨h1, h2⟩
      · have h1 := (Finset.mem_filter.mp hi).2
        have h2 := (Finset.mem_filter.mp hj).2
        have hed : (e.1 * M + i.val, e.2 * M + j.val) ∈ G.edges :=
          List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨e, he, mem_blockEdges.mpr ⟨i.val, i.2, j.val, j.2, rfl, rfl⟩⟩)
        exact h _ hed ⟨h1, h2⟩
    · rintro ⟨hdiag, hcross⟩ e he ⟨hu, hv⟩
      rw [List.mem_append] at he
      rcases he with h1 | h2
      · obtain ⟨a, ha, hbe⟩ := List.mem_flatMap.mp h1
        have ha_lt := List.mem_range.mp ha
        obtain ⟨i, hi, j, hj, h1', h2'⟩ := mem_blockEdges.mp hbe
        rw [← h1'] at hu; rw [← h2'] at hv
        exact hdiag ⟨a, ha_lt⟩
          ⟨⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩,
           ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
      · obtain ⟨ed, hed, hbe⟩ := List.mem_flatMap.mp h2
        obtain ⟨i, hi, j, hj, h1', h2'⟩ := mem_blockEdges.mp hbe
        rw [← h1'] at hu; rw [← h2'] at hv
        exact hcross ed hed
          ⟨⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩,
           ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
  set AllIS := ((Finset.range (n * M)).powerset ×ˢ (Finset.range (n * M)).powerset).filter
    (fun ST => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2))
  let IsCompleteIS (ST : Finset ℕ × Finset ℕ) : Prop :=
    ∀ a : Fin n, (blk a ST.1).Nonempty ∨ (blk a ST.2).Nonempty
  set CompIS := AllIS.filter IsCompleteIS
  set IncIS := AllIS.filter fun ST => ¬ IsCompleteIS ST
  have hsplit_card : numBIS G = CompIS.card + IncIS.card := by
    rw [numBIS_of_valid hvalid]
    exact (Finset.card_filter_add_card_filter_not IsCompleteIS (s := AllIS)).symm
  -- Bijection between `CompIS` and `GoodSig × (Fin n → NonemptySubsets (Fin M))`.
  set GoodSig : Finset (Fin n → Bool) := Finset.univ.filter fun σ : Fin n → Bool =>
    ∀ e ∈ freeEdges,
      (if h : e.1 < n then σ ⟨e.1, h⟩ else false) = true →
      (if h : e.2 < n then σ ⟨e.2, h⟩ else false) = true
  set NE : Finset (Finset (Fin M)) := Finset.univ.filter Finset.Nonempty
  have hNE_card : NE.card = 2 ^ M - 1 := by
    have h1 : NE = Finset.univ.erase (∅ : Finset (Fin M)) := by
      ext s; simp [NE, Finset.nonempty_iff_ne_empty]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hComp_card : CompIS.card = (2 ^ M - 1) ^ n * c := by
    have hprod_card : (GoodSig ×ˢ Fintype.piFinset (fun _ : Fin n => NE)).card =
        (2 ^ M - 1) ^ n * c := by
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hNE_card, mul_comm]
    rw [← hprod_card]
    refine Finset.card_bij
      (fun ST _ => (fun a : Fin n => decide (blk a ST.1).Nonempty,
        fun a : Fin n => if (blk a ST.1).Nonempty then blk a ST.1 else blk a ST.2))
      (fun ST hST => ?_) (fun ST₁ h1 ST₂ h2 heq => ?_) (fun p hp => ?_)
    · obtain ⟨hAll, hComp⟩ := Finset.mem_filter.mp hST
      obtain ⟨_, _, hdiag, hcross⟩ := (hST_mem ST).mp hAll
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨Finset.mem_univ _, fun e he h1 => ?_⟩, fun a => ?_⟩
      · simp only [(hfe e he).1, (hfe e he).2, ↓reduceDIte, decide_eq_true_eq] at h1 ⊢
        rcases hComp ⟨e.2, (hfe e he).2⟩ with hne1 | hne2
        · exact hne1
        · exact absurd ⟨h1, hne2⟩ (hcross e he)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases h1 : (blk a ST.1).Nonempty
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          exact (hComp a).resolve_left h1
    · obtain ⟨hAll1, hComp1⟩ := Finset.mem_filter.mp h1
      obtain ⟨hAll2, hComp2⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1L, h1R, hdiag1, _⟩ := (hST_mem ST₁).mp hAll1
      obtain ⟨h2L, h2R, hdiag2, _⟩ := (hST_mem ST₂).mp hAll2
      obtain ⟨hsig, hsub⟩ := Prod.mk.inj heq
      have hblks : ∀ a : Fin n, blk a ST₁.1 = blk a ST₂.1 ∧ blk a ST₁.2 = blk a ST₂.2 := by
        intro a
        have hs := congrFun hsig a
        have hb := congrFun hsub a
        by_cases ha1 : (blk a ST₁.1).Nonempty
        · have ha2 : (blk a ST₂.1).Nonempty := by simpa [ha1] using hs.symm
          have h1e : blk a ST₁.2 = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun h => hdiag1 a ⟨ha1, h⟩
          have h2e : blk a ST₂.2 = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun h => hdiag2 a ⟨ha2, h⟩
          simp only [ha1, ha2, ↓reduceIte] at hb
          exact ⟨hb, h1e.trans h2e.symm⟩
        · have ha2 : ¬ (blk a ST₂.1).Nonempty := by simpa [ha1] using hs.symm
          have h1e : blk a ST₁.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha1
          have h2e : blk a ST₂.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha2
          simp only [ha1, ha2, ↓reduceIte] at hb
          exact ⟨h1e.trans h2e.symm, hb⟩
      have hrecon : ∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ Finset.range (n * M) → S₂ ⊆ Finset.range (n * M) →
          (∀ a : Fin n, blk a S₁ = blk a S₂) → S₁ = S₂ := by
        intro S₁ S₂ hS1 hS2 hb
        ext x
        by_cases hx : x < n * M
        · have ha : x / M < n := (Nat.div_lt_iff_lt_mul hM_pos).mpr hx
          have hi : x % M < M := Nat.mod_lt x hM_pos
          have hdm : (x / M) * M + x % M = x := by
            have := Nat.div_add_mod x M; rw [mul_comm] at this; omega
          have hmem := Finset.ext_iff.mp (hb ⟨x / M, ha⟩) ⟨x % M, hi⟩
          simpa [blk, hdm] using hmem
        · have h1' : x ∉ S₁ := fun h => hx (Finset.mem_range.mp (hS1 h))
          have h2' : x ∉ S₂ := fun h => hx (Finset.mem_range.mp (hS2 h))
          simp [h1', h2']
      exact Prod.ext (hrecon ST₁.1 ST₂.1 h1L h2L fun a => (hblks a).1)
        (hrecon ST₁.2 ST₂.2 h1R h2R fun a => (hblks a).2)
    · rcases p with ⟨σ, f⟩
      rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hp
      obtain ⟨⟨_, hσ⟩, hf⟩ := hp
      have hf_ne : ∀ a : Fin n, (f a).Nonempty := fun a => (Finset.mem_filter.mp (hf a)).2
      let S₁ : Finset ℕ := (Finset.range (n * M)).filter fun x =>
        if h : x / M < n then σ ⟨x / M, h⟩ = true ∧ ⟨x % M, Nat.mod_lt x hM_pos⟩ ∈ f ⟨x / M, h⟩
        else False
      let S₂ : Finset ℕ := (Finset.range (n * M)).filter fun x =>
        if h : x / M < n then σ ⟨x / M, h⟩ = false ∧ ⟨x % M, Nat.mod_lt x hM_pos⟩ ∈ f ⟨x / M, h⟩
        else False
      have hblk1 : ∀ a : Fin n, blk a S₁ = if σ a = true then f a else ∅ := by
        intro a; ext i
        have hlt : a.val * M + i.val < n * M := by
          calc a.val * M + i.val < a.val * M + M := by omega
            _ = (a.val + 1) * M := by ring
            _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
        have hdiv : (a.val * M + i.val) / M = a.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt i.2, add_zero]
        have hmod : (a.val * M + i.val) % M = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        have ha_lt' : (a.val * M + i.val) / M < n := by rw [hdiv]; exact a.2
        have ha_eq : (⟨(a.val * M + i.val) / M, ha_lt'⟩ : Fin n) = a := Fin.ext hdiv
        have hi_eq : (⟨(a.val * M + i.val) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = i := Fin.ext hmod
        simp only [blk, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, hlt,
          ha_lt', ↓reduceDIte, ha_eq, hi_eq]
        cases σ a <;> simp
      have hblk2 : ∀ a : Fin n, blk a S₂ = if σ a = false then f a else ∅ := by
        intro a; ext i
        have hlt : a.val * M + i.val < n * M := by
          calc a.val * M + i.val < a.val * M + M := by omega
            _ = (a.val + 1) * M := by ring
            _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
        have hdiv : (a.val * M + i.val) / M = a.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt i.2, add_zero]
        have hmod : (a.val * M + i.val) % M = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        have ha_lt' : (a.val * M + i.val) / M < n := by rw [hdiv]; exact a.2
        have ha_eq : (⟨(a.val * M + i.val) / M, ha_lt'⟩ : Fin n) = a := Fin.ext hdiv
        have hi_eq : (⟨(a.val * M + i.val) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = i := Fin.ext hmod
        simp only [blk, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, hlt,
          ha_lt', ↓reduceDIte, ha_eq, hi_eq]
        cases σ a <;> simp
      refine ⟨(S₁, S₂), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨(hST_mem (S₁, S₂)).mpr ⟨Finset.filter_subset _ _, Finset.filter_subset _ _,
          fun a => ?_, fun e he => ?_⟩, fun a => ?_⟩
        · rw [hblk1 a, hblk2 a]; cases σ a <;> simp
        · rw [hblk1, hblk2]
          rintro ⟨h1, h2⟩
          cases hσ1 : σ ⟨e.1, (hfe e he).1⟩
          · simp [hσ1] at h1
          · have hσ2 : σ ⟨e.2, (hfe e he).2⟩ = true := by
              have := hσ e he (by simp [(hfe e he).1, hσ1])
              simpa [(hfe e he).2] using this
            rw [hσ2] at h2
            simp at h2
        · rw [hblk1 a, hblk2 a]; cases σ a <;> simp [hf_ne a]
      · refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
        · dsimp only; rw [hblk1 a]; cases σ a <;> simp [hf_ne a]
        · dsimp only; rw [hblk1 a, hblk2 a]; cases σ a <;> simp [hf_ne a]
  -- Upper bound on `IncIS.card`: at least one block `a₀` is completely empty (`(∅, ∅)`).
  have hInc_card : IncIS.card ≤ n * 2 ^ (n - 1) * 2 ^ (M * (n - 1)) := by
    let BadAt (a₀ : Fin n) : Finset (Finset ℕ × Finset ℕ) :=
      AllIS.filter fun ST => blk a₀ ST.1 = ∅ ∧ blk a₀ ST.2 = ∅
    have hsub : IncIS ⊆ Finset.univ.biUnion BadAt := by
      intro ST hST
      obtain ⟨hAll, hnotC⟩ := Finset.mem_filter.mp hST
      simp only [IsCompleteIS, not_forall, not_or] at hnotC
      obtain ⟨a₀, h1, h2⟩ := hnotC
      exact Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨hAll, Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2⟩⟩
    have hBad_card : ∀ a₀ : Fin n, (BadAt a₀).card ≤ 2 ^ (n - 1) * 2 ^ (M * (n - 1)) := by
      intro a₀
      let eOther : Fin (n - 1) ≃ {a : Fin n // a ≠ a₀} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq])).symm
      let encode : (Finset ℕ × Finset ℕ) → (Fin (n - 1) → Bool × Finset (Fin M)) :=
        fun ST k =>
          let a := (eOther k).1
          if (blk a ST.1).Nonempty then (true, blk a ST.1) else (false, blk a ST.2)
      have hinj : Set.InjOn encode (BadAt a₀) := by
        intro ST₁ h1 ST₂ h2 heq
        obtain ⟨hAll1, h01, h02⟩ := Finset.mem_filter.mp h1
        obtain ⟨hAll2, h01', h02'⟩ := Finset.mem_filter.mp h2
        obtain ⟨h1L, h1R, hdiag1, _⟩ := (hST_mem ST₁).mp hAll1
        obtain ⟨h2L, h2R, hdiag2, _⟩ := (hST_mem ST₂).mp hAll2
        have hblks : ∀ a : Fin n, blk a ST₁.1 = blk a ST₂.1 ∧ blk a ST₁.2 = blk a ST₂.2 := by
          intro a
          by_cases ha : a = a₀
          · subst ha; exact ⟨h01.trans h01'.symm, h02.trans h02'.symm⟩
          · let k := eOther.symm ⟨a, ha⟩
            have hk : (eOther k).1 = a := by simp [k]
            have he := congrFun heq k
            dsimp only [encode] at he
            rw [hk] at he
            by_cases ha1 : (blk a ST₁.1).Nonempty
            · by_cases ha2 : (blk a ST₂.1).Nonempty
              · simp only [ha1, ha2, ↓reduceIte, Prod.mk.injEq, true_and] at he
                exact ⟨he, (Finset.not_nonempty_iff_eq_empty.mp fun h => hdiag1 a ⟨ha1, h⟩).trans
                  (Finset.not_nonempty_iff_eq_empty.mp fun h => hdiag2 a ⟨ha2, h⟩).symm⟩
              · simp [ha1, ha2] at he
            · by_cases ha2 : (blk a ST₂.1).Nonempty
              · simp [ha1, ha2] at he
              · simp only [ha1, ha2, ↓reduceIte, Prod.mk.injEq, true_and] at he
                exact ⟨(Finset.not_nonempty_iff_eq_empty.mp ha1).trans
                  (Finset.not_nonempty_iff_eq_empty.mp ha2).symm, he⟩
        have hrecon : ∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ Finset.range (n * M) →
            S₂ ⊆ Finset.range (n * M) → (∀ a : Fin n, blk a S₁ = blk a S₂) → S₁ = S₂ := by
          intro S₁ S₂ hS1 hS2 hb
          ext x
          by_cases hx : x < n * M
          · have ha : x / M < n := (Nat.div_lt_iff_lt_mul hM_pos).mpr hx
            have hi : x % M < M := Nat.mod_lt x hM_pos
            have hdm : (x / M) * M + x % M = x := by
              have := Nat.div_add_mod x M; rw [mul_comm] at this; omega
            have hmem := Finset.ext_iff.mp (hb ⟨x / M, ha⟩) ⟨x % M, hi⟩
            simpa [blk, hdm] using hmem
          · have h1' : x ∉ S₁ := fun h => hx (Finset.mem_range.mp (hS1 h))
            have h2' : x ∉ S₂ := fun h => hx (Finset.mem_range.mp (hS2 h))
            simp [h1', h2']
        exact Prod.ext (hrecon ST₁.1 ST₂.1 h1L h2L fun a => (hblks a).1)
          (hrecon ST₁.2 ST₂.2 h1R h2R fun a => (hblks a).2)
      calc (BadAt a₀).card
          = ((BadAt a₀).image encode).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (n - 1) → Bool × Finset (Fin M))).card :=
            Finset.card_le_univ _
        _ = (2 * 2 ^ M) ^ (n - 1) := by
            simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              Fintype.card_finset, Fintype.card_fin]
        _ = 2 ^ (n - 1) * 2 ^ (M * (n - 1)) := by
            rw [mul_pow, ← pow_mul]
    calc IncIS.card
        ≤ (Finset.univ.biUnion BadAt).card := Finset.card_le_card hsub
      _ ≤ ∑ a₀ : Fin n, (BadAt a₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _a₀ : Fin n, 2 ^ (n - 1) * 2 ^ (M * (n - 1)) :=
          Finset.sum_le_sum fun a₀ _ => hBad_card a₀
      _ = n * 2 ^ (n - 1) * 2 ^ (M * (n - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  exact ⟨hvalid, by omega, by omega⟩

theorem blowup_err_bound {n p : ℕ} (hn : 1 ≤ n) (hp : 0 < p) :
    let M := 2 * n + 2 * p + 10
    n * 2 ^ (n - 1) * 2 ^ (M * (n - 1)) * (16 * p) ≤ (2 ^ M - 1) ^ n := by
  intro M
  have hhalf : 2 ^ (M * n - 1) ≤ (2 ^ M - 1) ^ n := by
    -- `(2^M - 1)^n * 2 ≥ 2^(M * n)` via `(2^M - 1)^n ≥ 2^(M * n) - n * 2^(M * (n - 1))`
    have hbern : ∀ k : ℕ, 2 ^ (M * k) ≤ (2 ^ M - 1) ^ k + k * 2 ^ (M * k) / 2 ^ M := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
        have hstep : 2 ^ (M * (k + 1)) = 2 ^ M * 2 ^ (M * k) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        have hpow : (2 ^ M - 1) ^ (k + 1) = (2 ^ M - 1) * (2 ^ M - 1) ^ k := by
          rw [pow_succ, mul_comm]
        have hdiv : (k + 1) * 2 ^ (M * (k + 1)) / 2 ^ M = (k + 1) * 2 ^ (M * k) := by
          rw [hstep, show (k + 1) * (2 ^ M * 2 ^ (M * k)) = 2 ^ M * ((k + 1) * 2 ^ (M * k))
            by ring, Nat.mul_div_cancel_left _ (by positivity)]
        have hdiv_k : k * 2 ^ (M * k) / 2 ^ M ≤ k * 2 ^ (M * k) := Nat.div_le_self _ _
        have hle_pow : (2 ^ M - 1) ^ k ≤ 2 ^ (M * k) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.sub_le _ _) k
        have hmul : 2 ^ M * 2 ^ (M * k) ≤
            2 ^ M * (2 ^ M - 1) ^ k + 2 ^ M * (k * 2 ^ (M * k) / 2 ^ M) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ ih
        have hdiv_mul : 2 ^ M * (k * 2 ^ (M * k) / 2 ^ M) ≤ k * 2 ^ (M * k) :=
          Nat.mul_div_le _ _
        have hsub : 2 ^ M * (2 ^ M - 1) ^ k = (2 ^ M - 1) * (2 ^ M - 1) ^ k + (2 ^ M - 1) ^ k := by
          have := Nat.sub_add_cancel h2M
          calc 2 ^ M * (2 ^ M - 1) ^ k = (2 ^ M - 1 + 1) * (2 ^ M - 1) ^ k := by rw [this]
            _ = (2 ^ M - 1) * (2 ^ M - 1) ^ k + (2 ^ M - 1) ^ k := by ring
        rw [hdiv, hstep, hpow]
        have : (k + 1) * 2 ^ (M * k) = k * 2 ^ (M * k) + 2 ^ (M * k) := by ring
        omega
    have hb := hbern n
    have hdiv : n * 2 ^ (M * n) / 2 ^ M = n * 2 ^ (M * (n - 1)) := by
      have hMn : M * n = M + M * (n - 1) := by
        cases n with
        | zero => omega
        | succ n' => simp [Nat.mul_succ]; ring
      rw [hMn, pow_add, show n * (2 ^ M * 2 ^ (M * (n - 1))) =
        2 ^ M * (n * 2 ^ (M * (n - 1))) by ring, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv] at hb
    have h2n : 2 * n ≤ 2 ^ M := by
      have h1 : 2 * n < 2 ^ (2 * n) := Nat.lt_two_pow_self
      have h2 : 2 ^ (2 * n) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hMn : M * n = M + M * (n - 1) := by
      cases n with
      | zero => omega
      | succ n' => simp [Nat.mul_succ]; ring
    have h2_half : 2 * (n * 2 ^ (M * (n - 1))) ≤ 2 ^ (M * n) := by
      rw [hMn, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ h2n
    have hpow2 : 2 * 2 ^ (M * n - 1) = 2 ^ (M * n) := by
      have hpos : 1 ≤ M * n := Nat.mul_pos (by omega) hn
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  have hsmall : n * 2 ^ (n - 1) * (16 * p) ≤ 2 ^ (M - 1) := by
    have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have hp2 : p ≤ 2 ^ p := Nat.le_of_lt Nat.lt_two_pow_self
    calc n * 2 ^ (n - 1) * (16 * p)
        ≤ 2 ^ n * 2 ^ n * (2 ^ 4 * 2 ^ p) := by
          have h1 : n * 2 ^ (n - 1) ≤ 2 ^ n * 2 ^ n :=
            Nat.mul_le_mul hn2 (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h2 : 16 * p ≤ 2 ^ 4 * 2 ^ p := Nat.mul_le_mul (by norm_num) hp2
          exact Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * n + p + 4) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp : M - 1 + M * (n - 1) = M * n - 1 := by
    have hMn : M * n = M + M * (n - 1) := by
      cases n with
      | zero => omega
      | succ n' => simp [Nat.mul_succ]; ring
    omega
  calc n * 2 ^ (n - 1) * 2 ^ (M * (n - 1)) * (16 * p)
      = (n * 2 ^ (n - 1) * (16 * p)) * 2 ^ (M * (n - 1)) := by ring
    _ ≤ 2 ^ (M - 1) * 2 ^ (M * (n - 1)) := Nat.mul_le_mul_right _ hsmall
    _ = 2 ^ (M * n - 1) := by rw [← pow_add, hexp]
    _ ≤ (2 ^ M - 1) ^ n := hhalf


end IMToBIS

end Papers.arxiv_1001_4987
