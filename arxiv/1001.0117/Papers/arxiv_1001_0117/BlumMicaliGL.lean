module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Gu, John M. Hitchcock, A. Pavan,
   "Collapsing and Separating Completeness Notions under Average-Case and Worst-Case
   Hypotheses", arXiv:1001.0117, https://arxiv.org/abs/1001.0117. Original paper copyright (c)
   2010 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0117.Defs
public import Papers.arxiv_1001_0117.OWPHardLang
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLSynthesis
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Crypto.Computational.GoldreichLevin.Decoding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Goldreich–Levin inversion and circuit helpers for `bmTag`

Provides the Goldreich–Levin next-bit predictor / list-decoding reduction, tag-flipping circuits,
inner-product circuit bounds, `Fin.append` indexing, and subexponential asymptotic comparisons used
to establish computational indistinguishability of `bmTag` in `BlumMicaliPRG`.

## Main results

* `exists_inverter_of_distinguish`: turns any next-bit distinguisher with auxiliary suffix bits into
  a Goldreich–Levin inversion circuit for a permutation on `BitString k`.
* `exists_circuit_flipTag`: absorbs a two-bit tag XOR into a distinguisher circuit at cost `+2`.
* `glCost_le_bound`: polynomial-in-`2^K` upper bound on `glCost`.
* `eventually_poly_mul_two_pow_le`: compares `C (n + 1)^D 2^(A n^α)` with `2^(c₀ n^β)` for `α < β`.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open Finset Filter

/-! ### Bit-string, `Fin.append`, permutation, and inner-product helpers -/

/-- Coordinate-wise evaluation of `Fin.append` by natural-number index. -/
theorem fin_append_val {m n : ℕ} (a : BitString m) (b : BitString n) (j : Fin (m + n)) :
    Fin.append a b j = if h : j.val < m then a ⟨j.val, h⟩ else b ⟨j.val - m, by omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Fin.append_left, i.isLt]
  · simp [Fin.append_right, show ¬ (m + i.val < m) by omega]

/-- Converting a length-`n` list to a `BitString n` and back recovers the list. -/
theorem ofFn_ofList_eq_bm {n : ℕ} {l : List Bool} (hl : l.length = n) :
    List.ofFn (BitString.ofList n l) = l := by
  refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 => ?_
  rw [List.getElem_ofFn]
  dsimp only [BitString.ofList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Converting a `BitString n` to a list and back recovers the `BitString n`. -/
theorem ofList_ofFn_eq_bm {n : ℕ} (v : BitString n) :
    BitString.ofList n (List.ofFn v) = v := by
  funext i
  dsimp only [BitString.ofList]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
    Option.getD_some, List.getElem_ofFn]

/-- The inverse of a length-preserving bijection on `List Bool` is length-preserving. -/
theorem invFun_length_of_owp {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length) (y : List Bool) :
    (Function.invFun π y).length = y.length := by
  have h1 := Function.rightInverse_invFun hbij.2 y
  have h2 := hlen (Function.invFun π y)
  rw [h1] at h2
  exact h2.symm

/-- The permutation on `BitString k` induced by a length-preserving bijection on `List Bool`. -/
noncomputable def piPerm {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length) (k : ℕ) :
    Equiv.Perm (BitString k) where
  toFun s := BitString.ofList k (π (List.ofFn s))
  invFun y := BitString.ofList k (Function.invFun π (List.ofFn y))
  left_inv s := by
    dsimp only
    have h1 : List.ofFn (BitString.ofList k (π (List.ofFn s))) = π (List.ofFn s) :=
      ofFn_ofList_eq_bm (by rw [hlen, List.length_ofFn])
    rw [h1, Function.leftInverse_invFun hbij.1, ofList_ofFn_eq_bm]
  right_inv y := by
    dsimp only
    have h1 : List.ofFn (BitString.ofList k (Function.invFun π (List.ofFn y))) =
        Function.invFun π (List.ofFn y) :=
      ofFn_ofList_eq_bm (by rw [invFun_length_of_owp hbij hlen, List.length_ofFn])
    rw [h1, Function.rightInverse_invFun hbij.2, ofList_ofFn_eq_bm]

/-- Forward action of `piPerm` on bit strings as lists. -/
theorem ofFn_piPerm {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length) {k : ℕ}
    (s : BitString k) :
    List.ofFn (piPerm hbij hlen k s) = π (List.ofFn s) :=
  ofFn_ofList_eq_bm (by rw [hlen, List.length_ofFn])

/-- Formula for the inverse action `(piPerm hbij hlen k).symm`. -/
theorem piPerm_symm_apply {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length) {k : ℕ}
    (y : BitString k) :
    (piPerm hbij hlen k).symm y = BitString.ofList k (Function.invFun π (List.ofFn y)) := by
  rfl

/-- Forward coordinate formula for `piPerm`. -/
theorem piPerm_apply {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length) {k : ℕ}
    (s : BitString k) :
    piPerm hbij hlen k s = BitString.ofList k (π (List.ofFn s)) := by
  rfl

/-- `bitInnerProd` on `List.ofFn s` and `List.ofFn r` agrees with the `GF(2)` dot product
`s ⬝ᵥ r`. -/
theorem bitInnerProd_ofFn {k : ℕ} (s r : BitString k) :
    bitInnerProd (List.ofFn s) (List.ofFn r) = s ⬝ᵥ r := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k),
      decide (((List.range m).filter fun j =>
        (List.ofFn s).getD j false && (List.ofFn r).getD j false).length % 2 = 1) =
      ∑ i : Fin m, s ⟨i.val, by omega⟩ * r ⟨i.val, by omega⟩ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      rw [← ih (by omega)]
      have hsi : (List.ofFn s).getD m false = s ⟨m, hm⟩ := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hm),
          Option.getD_some, List.getElem_ofFn]
      have hri : (List.ofFn r).getD m false = r ⟨m, hm⟩ := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hm),
          Option.getD_some, List.getElem_ofFn]
      set L := ((List.range m).filter fun j =>
        (List.ofFn s).getD j false && (List.ofFn r).getD j false).length
      change decide ((L + ([m].filter fun j =>
          (List.ofFn s).getD j false && (List.ofFn r).getD j false).length) % 2 = 1) =
        decide (L % 2 = 1) + s ⟨m, hm⟩ * r ⟨m, hm⟩
      simp only [List.filter_cons, List.filter_nil, hsi, hri, Bool.add_eq_xor, Bool.mul_eq_and]
      rcases Nat.mod_two_eq_zero_or_one L with hL | hL <;>
        cases s ⟨m, hm⟩ <;> cases r ⟨m, hm⟩ <;> simp [hL, Nat.add_mod]
  rw [bitInnerProd_eq_decide_filter List.length_ofFn]
  exact hgen k le_rfl

/-! ### Yao next-bit predictor and Goldreich–Levin inversion -/

private lemma bool_pred_identity (v0 v1 a : Bool) :
    (if (!v0) = a then (1 : ℝ) else 0) + (if v1 = a then (1 : ℝ) else 0) =
      1 + 2 * (if (if a then v1 else v0) = true then (1 : ℝ) else 0) -
        ((if v0 = true then (1 : ℝ) else 0) + (if v1 = true then (1 : ℝ) else 0)) := by
  cases a <;> cases v0 <;> cases v1 <;> norm_num

private lemma yao_nextBit_predictor {k sT : ℕ} {γ : ℝ}
    (πP : Equiv.Perm (BitString k))
    (T : BooleanFunction ((k + k) + 1))
    (hT : complexity interpretation (single T) ≤ sT)
    (hdist : γ <
      (#(univ.filter fun p : BitString k × BitString k =>
          T (Fin.append (Fin.append (πP p.1) p.2) (fun _ => p.1 ⬝ᵥ p.2)) = true) : ℝ) /
          (2 : ℝ) ^ (k + k) -
      (#(univ.filter fun q : (BitString k × BitString k) × Bool =>
          T (Fin.append (Fin.append (πP q.1.1) q.1.2) (fun _ => q.2)) = true) : ℝ) /
          (2 : ℝ) ^ (k + k + 1)) :
    ∃ P : BooleanFunction (k + k),
      complexity interpretation (single P) ≤ sT + 3 ∧
      (1 / 2 + γ) * (2 : ℝ) ^ k <
        ∑ s : BitString k, GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s := by
  classical
  let P₀ : BooleanFunction (k + k) := fun v => !(T (Fin.append v (fun _ => false)))
  let P₁ : BooleanFunction (k + k) := fun v => T (Fin.append v (fun _ => true))
  have hP₁_comp : complexity interpretation (single P₁) ≤ sT + 2 := by
    have h1 := complexity_substitute_le (appendInputs (fun _ : Fin 1 => true)) T
    have heq :
        (fun v : BitString (k + k) => T (substitute (appendInputs (fun _ : Fin 1 => true)) v)) =
          P₁ := by funext v; simp [P₁]
    rw [heq] at h1
    omega
  have hP₀_comp : complexity interpretation (single P₀) ≤ sT + 3 := by
    have h1 := complexity_substitute_le (appendInputs (fun _ : Fin 1 => false)) T
    set Q : BooleanFunction (k + k) := fun v => T (Fin.append v (fun _ => false))
    have hQ : complexity interpretation (single Q) ≤ sT + 2 := by
      have heq : (fun v : BitString (k + k) =>
          T (substitute (appendInputs (fun _ : Fin 1 => false)) v)) = Q := by
        funext v; simp [Q]
      rw [heq] at h1; omega
    obtain ⟨c, hc, hsize⟩ := complexity_le_iff.1 hQ
    have hsyn : Synthesis interpretation (inputs (k + k)) {P₀} (sT + 3) := by
      have hsc : Synthesis interpretation (inputs (k + k)) {Q} (sT + 2) :=
        (Synthesis.circuit (s := inputs (k + k)) c (fun i x => x i) fun i => ⟨i, rfl⟩).mono
          Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, funext fun x => congrFun (hc x) 0⟩) hsize
      exact hsc.not
    exact Synthesis.complexity_le hsyn
  have hpt (s r : BitString k) :
      (if P₀ (Fin.append (πP s) r) = s ⬝ᵥ r then (1 : ℝ) else 0) +
      (if P₁ (Fin.append (πP s) r) = s ⬝ᵥ r then (1 : ℝ) else 0) =
      1 + 2 *
          (if T (Fin.append (Fin.append (πP s) r) (fun _ => s ⬝ᵥ r)) = true then (1 : ℝ) else 0) -
        ((if T (Fin.append (Fin.append (πP s) r) (fun _ => false)) = true then (1 : ℝ) else 0) +
         (if T (Fin.append (Fin.append (πP s) r) (fun _ => true)) = true then (1 : ℝ) else 0)) := by
    dsimp only [P₀, P₁]
    have hsel : T (Fin.append (Fin.append (πP s) r) (fun _ => s ⬝ᵥ r)) =
        if s ⬝ᵥ r then T (Fin.append (Fin.append (πP s) r) (fun _ => true))
        else T (Fin.append (Fin.append (πP s) r) (fun _ => false)) := by
      cases (s ⬝ᵥ r) <;> rfl
    rw [hsel]
    exact bool_pred_identity _ _ (s ⬝ᵥ r)
  have hsum_ag (P : BooleanFunction (k + k)) :
      ∑ s : BitString k, GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s =
        (∑ p : BitString k × BitString k,
          if P (Fin.append (πP p.1) p.2) = p.1 ⬝ᵥ p.2 then (1 : ℝ) else 0) / (2 : ℝ) ^ k := by
    have h1 (s : BitString k) :
        GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s =
          (∑ r : BitString k, if P (Fin.append (πP s) r) = s ⬝ᵥ r then (1 : ℝ) else 0) /
            (2 : ℝ) ^ k := by
      rw [GoldreichLevin.agreement, PMF.integral_eq_sum]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, BitString.card,
        ENNReal.toReal_natCast, smul_eq_mul, GoldreichLevin.score, inv_mul_eq_div]
      rw [← Finset.sum_div, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [h1, ← Finset.sum_div, Fintype.sum_prod_type]
  have hsum_T_rand :
      (#(univ.filter fun q : (BitString k × BitString k) × Bool =>
          T (Fin.append (Fin.append (πP q.1.1) q.1.2) (fun _ => q.2)) = true) : ℝ) =
      ∑ p : BitString k × BitString k,
        ((if T (Fin.append (Fin.append (πP p.1) p.2) (fun _ => false)) = true then (1 : ℝ) else 0) +
         (if T (Fin.append (Fin.append (πP p.1) p.2) (fun _ => true)) = true
          then (1 : ℝ) else 0)) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp
  have hsum_T_real :
      (#(univ.filter fun p : BitString k × BitString k =>
          T (Fin.append (Fin.append (πP p.1) p.2) (fun _ => p.1 ⬝ᵥ p.2)) = true) : ℝ) =
      ∑ p : BitString k × BitString k,
        if T (Fin.append (Fin.append (πP p.1) p.2) (fun _ => p.1 ⬝ᵥ p.2)) = true then (1 : ℝ)
        else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]; simp
  have htot :
      (∑ s : BitString k, GoldreichLevin.agreement (fun r => P₀ (Fin.append (πP s) r)) s) +
      (∑ s : BitString k, GoldreichLevin.agreement (fun r => P₁ (Fin.append (πP s) r)) s) >
        (1 + 2 * γ) * (2 : ℝ) ^ k := by
    rw [hsum_ag P₀, hsum_ag P₁, ← add_div, ← Finset.sum_add_distrib]
    have hsum_eq :
        ∑ p : BitString k × BitString k,
          ((if P₀ (Fin.append (πP p.1) p.2) = p.1 ⬝ᵥ p.2 then (1 : ℝ) else 0) +
           (if P₁ (Fin.append (πP p.1) p.2) = p.1 ⬝ᵥ p.2 then (1 : ℝ) else 0)) =
        (2 : ℝ) ^ (k + k) +
          2 * (#(univ.filter fun p : BitString k × BitString k =>
            T (Fin.append (Fin.append (πP p.1) p.2) (fun _ => p.1 ⬝ᵥ p.2)) = true) : ℝ) -
          (#(univ.filter fun q : (BitString k × BitString k) × Bool =>
            T (Fin.append (Fin.append (πP q.1.1) q.1.2) (fun _ => q.2)) = true) : ℝ) := by
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, card_univ, Fintype.card_prod, BitString.card, nsmul_eq_mul, mul_one,
        ← pow_add, Nat.cast_pow, Nat.cast_ofNat, hsum_T_real, hsum_T_rand]
    rw [hsum_eq, gt_iff_lt, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have hdist' := mul_lt_mul_of_pos_right hdist (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ (k + k))
    have hpow2 : (2 : ℝ) ^ (k + k + 1) = 2 * (2 : ℝ) ^ (k + k) := by rw [pow_succ, mul_comm]
    have hpowk : (2 : ℝ) ^ (k + k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := pow_add 2 k k
    rw [hpow2] at hdist'
    field_simp at hdist'
    rw [mul_assoc, ← hpowk]
    linarith
  by_cases h0 : (1 / 2 + γ) * (2 : ℝ) ^ k <
      ∑ s : BitString k, GoldreichLevin.agreement (fun r => P₀ (Fin.append (πP s) r)) s
  · exact ⟨P₀, hP₀_comp, h0⟩
  · exact ⟨P₁, hP₁_comp.trans (by omega), by linarith⟩

private lemma gl_inverter_of_predictor {k sP : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (πP : Equiv.Perm (BitString k))
    (P : BooleanFunction (k + k))
    (hP : complexity interpretation (single P) ≤ sP)
    (hadv : (1 / 2 + γ) * (2 : ℝ) ^ k <
      ∑ s : BitString k, GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s) :
    let K := Nat.log 2 (⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ + 2) + 1
    ∃ C : Circuit signature k k, C.size ≤ glCost k K sP ∧
      (γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k ≤
        (#(univ.filter fun y : BitString k => C.eval interpretation y = πP.symm y) : ℝ) := by
  classical
  intro K
  have hK_pos : 0 < K := Nat.succ_pos _
  let Good : Finset (BitString k) :=
    univ.filter fun s =>
      1 / 2 + γ / 2 ≤ GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s
  have hGood_card : (γ / 2) * (2 : ℝ) ^ k < (#Good : ℝ) := by
    have hsplit : ∑ s : BitString k, GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s ≤
        (#Good : ℝ) * 1 + ((2 : ℝ) ^ k - (#Good : ℝ)) * (1 / 2 + γ / 2) := by
      have hsum_part := (Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (BitString k)))
        (p := fun s => 1 / 2 + γ / 2 ≤
          GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s)
        (f := fun s => GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s)).symm
      rw [hsum_part]
      have h1 : ∑ s ∈ Good, GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s ≤
          (#Good : ℝ) * 1 := by
        calc _ ≤ ∑ _s ∈ Good, (1 : ℝ) :=
              Finset.sum_le_sum fun s _ => GoldreichLevin.agreement_le_one _ _
          _ = (#Good : ℝ) * 1 := by simp
      set Bad := univ.filter fun s : BitString k =>
        ¬ (1 / 2 + γ / 2 ≤ GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s)
      have h2 : ∑ s ∈ Bad, GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s ≤
          (#Bad : ℝ) * (1 / 2 + γ / 2) := by
        calc _ ≤ ∑ _s ∈ Bad, (1 / 2 + γ / 2) :=
              Finset.sum_le_sum fun s hs => le_of_not_ge (mem_filter.1 hs).2
          _ = (#Bad : ℝ) * (1 / 2 + γ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_add : (#Good : ℝ) + (#Bad : ℝ) = (2 : ℝ) ^ k := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString k)))
          (p := fun s => 1 / 2 + γ / 2 ≤
            GoldreichLevin.agreement (fun r => P (Fin.append (πP s) r)) s)
        have h' : #Good + #Bad = 2 ^ k := by simpa [Good, Bad, BitString.card] using this
        exact_mod_cast h'
      have hBad_eq : (#Bad : ℝ) = (2 : ℝ) ^ k - (#Good : ℝ) := by linarith
      rw [hBad_eq] at h2
      linarith
    have hle1 : (0 : ℝ) ≤ (#Good : ℝ) := Nat.cast_nonneg _
    have hgamma : (γ / 2) * (2 : ℝ) ^ k < (#Good : ℝ) * (1 / 2 - γ / 2) := by linarith
    have hbound : (#Good : ℝ) * (1 / 2 - γ / 2) ≤ (#Good : ℝ) := by nlinarith
    linarith
  have hsizeK : (k : ℝ) ≤ 2 * (γ / 2) ^ 2 * ((2 ^ K - 1 : ℕ) : ℝ) := by
    have hlt : ⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ + 2 < 2 ^ K :=
      Nat.lt_pow_succ_log_self one_lt_two _
    have hceil : (k : ℝ) / (2 * (γ / 2) ^ 2) ≤ (2 ^ K - 1 : ℕ) := by
      have h1 : (k : ℝ) / (2 * (γ / 2) ^ 2) ≤ (⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : ⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ ≤ 2 ^ K - 1 := by omega
      exact h1.trans (by exact_mod_cast h2)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).1 hceil
  have hhit_ge (s : BitString k) (hs : s ∈ Good) :
      (Fintype.card (Fin K → BitString k) : ℝ) / 2 ≤
        (#(univ.filter fun masks : Fin K → BitString k =>
          s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks) : ℝ) := by
    have hfail := GoldreichLevin.decode_failure_le_half (fun r => P (Fin.append (πP s) r))
      s (γ / 2) (by positivity) hK_pos (mem_filter.1 hs).2 hsizeK
    rw [GoldreichLevin.decode, PMF.toOuterMeasure_map_apply] at hfail
    set μ := PMF.uniformOfFintype (Fin K → BitString k)
    set miss := univ.filter fun masks : Fin K → BitString k =>
      s ∉ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks
    set hit := univ.filter fun masks : Fin K → BitString k =>
      s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks
    have hmeas : μ.toOuterMeasure {masks | s ∉ GoldreichLevin.candidates
        (fun r => P (Fin.append (πP s) r)) masks} =
        (#miss : ENNReal) * (Fintype.card (Fin K → BitString k) : ENNReal)⁻¹ := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      simp only [Set.indicator, Set.mem_ofPred_eq, μ, PMF.uniformOfFintype_apply,
        Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, miss]
    change μ.toOuterMeasure {masks | s ∉ GoldreichLevin.candidates
      (fun r => P (Fin.append (πP s) r)) masks} ≤ 1 / 2 at hfail
    rw [hmeas] at hfail
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin K → BitString k) : ℝ) :=
      Nat.cast_pos.2 Fintype.card_pos
    have hmiss_r : (#miss : ℝ) / (Fintype.card (Fin K → BitString k) : ℝ) ≤ 1 / 2 := by
      have htr := ENNReal.toReal_mono (by norm_num) hfail
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← div_eq_mul_inv] at htr
      simpa using htr
    have hpart : (#hit : ℝ) + (#miss : ℝ) = (Fintype.card (Fin K → BitString k) : ℝ) := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin K → BitString k)))
        (p := fun masks => s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks)
      have h' : #hit + #miss = Fintype.card (Fin K → BitString k) := by
        simpa [hit, miss] using this
      exact_mod_cast h'
    rw [div_le_iff₀ hcard_pos] at hmiss_r
    linarith
  let hitCount (masks : Fin K → BitString k) (guess : BitString K) : ℕ :=
    #(univ.filter fun s : BitString k =>
      GoldreichLevin.candidate (fun r => P (Fin.append (πP s) r)) masks guess = s)
  have hsum_lb :
      (#Good : ℝ) * ((Fintype.card (Fin K → BitString k) : ℝ) / 2) ≤
        ∑ masks : Fin K → BitString k, ∑ guess : BitString K, (hitCount masks guess : ℝ) := by
    have h1 : (#Good : ℝ) * ((Fintype.card (Fin K → BitString k) : ℝ) / 2) ≤
        ∑ s ∈ Good, (#(univ.filter fun masks : Fin K → BitString k =>
          s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks) : ℝ) := by
      calc _ = ∑ _s ∈ Good, ((Fintype.card (Fin K → BitString k) : ℝ) / 2) := by simp
        _ ≤ _ := Finset.sum_le_sum hhit_ge
    have h2 : ∑ s ∈ Good, (#(univ.filter fun masks : Fin K → BitString k =>
          s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks) : ℝ) ≤
        ∑ s : BitString k, ∑ masks : Fin K → BitString k, ∑ guess : BitString K,
          if GoldreichLevin.candidate (fun r => P (Fin.append (πP s) r)) masks guess = s
          then (1 : ℝ) else 0 := by
      calc _ ≤ ∑ s : BitString k, (#(univ.filter fun masks : Fin K → BitString k =>
              s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ ≤ _ := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_le_sum fun masks _ => ?_
            by_cases hm : s ∈ GoldreichLevin.candidates (fun r => P (Fin.append (πP s) r)) masks
            · rw [ite_eq_left hm, Nat.cast_one]
              obtain ⟨g0, _, hg0⟩ := Finset.mem_image.1 hm
              calc (1 : ℝ) = (if GoldreichLevin.candidate (fun r => P (Fin.append (πP s) r))
                    masks g0 = s then (1 : ℝ) else 0) := by simp [hg0]
                _ ≤ ∑ guess : BitString K, if GoldreichLevin.candidate
                    (fun r => P (Fin.append (πP s) r)) masks guess = s then (1 : ℝ) else 0 :=
                  Finset.single_le_sum
                    (f := fun guess : BitString K =>
                      if GoldreichLevin.candidate (fun r => P (Fin.append (πP s) r))
                        masks guess = s then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (mem_univ g0)
            · rw [ite_eq_right hm, Nat.cast_zero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hswap : (∑ s : BitString k, ∑ masks : Fin K → BitString k, ∑ guess : BitString K,
          if GoldreichLevin.candidate (fun r => P (Fin.append (πP s) r)) masks guess = s
          then (1 : ℝ) else 0) =
        ∑ masks : Fin K → BitString k, ∑ guess : BitString K, (hitCount masks guess : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun masks _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun guess _ => ?_
      dsimp only [hitCount]
      rw [Finset.card_filter, Nat.cast_sum]
      simp
    exact h1.trans (h2.trans_eq hswap)
  have hex_mg : ∃ (masks : Fin K → BitString k) (guess : BitString K),
      (γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k ≤ (hitCount masks guess : ℝ) := by
    by_contra hall
    push Not at hall
    have htot : (∑ masks : Fin K → BitString k, ∑ guess : BitString K,
        (hitCount masks guess : ℝ)) <
        (Fintype.card (Fin K → BitString k) : ℝ) * (2 : ℝ) ^ K *
          ((γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k) := by
      have h1 : ∀ masks : Fin K → BitString k,
          (∑ guess : BitString K, (hitCount masks guess : ℝ)) <
            (2 : ℝ) ^ K * ((γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k) := fun masks => by
        calc ∑ guess : BitString K, (hitCount masks guess : ℝ)
            < ∑ _guess : BitString K, ((γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k) :=
              Finset.sum_lt_sum_of_nonempty univ_nonempty fun g _ => hall masks g
          _ = (2 : ℝ) ^ K * ((γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k) := by
              simp
      calc ∑ masks : Fin K → BitString k, ∑ guess : BitString K, (hitCount masks guess : ℝ)
          < ∑ _masks : Fin K → BitString k,
              ((2 : ℝ) ^ K * ((γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k)) :=
            Finset.sum_lt_sum_of_nonempty univ_nonempty fun m _ => h1 m
        _ = _ := by simp [mul_assoc]
    have hsimp : (Fintype.card (Fin K → BitString k) : ℝ) * (2 : ℝ) ^ K *
        ((γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k) =
        ((γ / 2) * (2 : ℝ) ^ k) * ((Fintype.card (Fin K → BitString k) : ℝ) / 2) := by
      field_simp; ring
    rw [hsimp] at htot
    have h2 : ((γ / 2) * (2 : ℝ) ^ k) * ((Fintype.card (Fin K → BitString k) : ℝ) / 2) <
        (#Good : ℝ) * ((Fintype.card (Fin K → BitString k) : ℝ) / 2) :=
      mul_lt_mul_of_pos_right hGood_card
        (div_pos (Nat.cast_pos.2 Fintype.card_pos) (by norm_num))
    linarith
  obtain ⟨masks, guess, hmg⟩ := hex_mg
  have hsyn := synthesis_candidate hP masks guess (S := inputs k) (fun i y => y i)
    fun i => ⟨i, rfl⟩
  obtain ⟨C, hCcomp, hCsize⟩ := hsyn.exists_circuit_outputs
  refine ⟨C, hCsize, ?_⟩
  have hcard_eq :
      #(univ.filter fun y : BitString k => C.eval interpretation y = πP.symm y) =
        hitCount masks guess := by
    refine Finset.card_equiv πP.symm fun y => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    have hev : C.eval interpretation y =
        GoldreichLevin.candidate (fun r => P (Fin.append y r)) masks guess := by
      funext j; exact congrFun (hCcomp y) j
    rw [hev]
  rw [hcard_eq]
  exact hmg

/-- Any circuit distinguishing `(πP s, r, s ⬝ᵥ r, z)` from `(πP s, r, b, z)` with advantage `> γ`
yields a Goldreich–Levin inverter circuit for `πP` of size `≤ glCost k K (sF + 6)`. -/
theorem exists_inverter_of_distinguish {k p sF : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (πP : Equiv.Perm (BitString k))
    (F : BooleanFunction (((k + k) + 1) + p))
    (hF : complexity interpretation (single F) ≤ sF)
    (hdist : γ <
      |(#(univ.filter fun q : (BitString k × BitString k) × BitString p =>
          F (Fin.append (Fin.append (Fin.append (πP q.1.1) q.1.2)
            (fun _ : Fin 1 => q.1.1 ⬝ᵥ q.1.2)) q.2) = true) : ℝ) / (2 : ℝ) ^ (k + k + p) -
        (#(univ.filter fun q : ((BitString k × BitString k) × Bool) × BitString p =>
          F (Fin.append (Fin.append (Fin.append (πP q.1.1.1) q.1.1.2)
            (fun _ : Fin 1 => q.1.2)) q.2) = true) : ℝ) / (2 : ℝ) ^ (k + k + 1 + p)|) :
    let K := Nat.log 2 (⌈(k : ℝ) / (2 * (γ / 2) ^ 2)⌉₊ + 2) + 1
    ∃ C : Circuit signature k k, C.size ≤ glCost k K (sF + 6) ∧
      (γ / (4 * (2 : ℝ) ^ K)) * (2 : ℝ) ^ k ≤
        (#(univ.filter fun y : BitString k => C.eval interpretation y = πP.symm y) : ℝ) := by
  classical
  let pReal (G : BooleanFunction (((k + k) + 1) + p)) : ℝ :=
    (#(univ.filter fun q : (BitString k × BitString k) × BitString p =>
      G (Fin.append (Fin.append (Fin.append (πP q.1.1) q.1.2)
        (fun _ : Fin 1 => q.1.1 ⬝ᵥ q.1.2)) q.2) = true) : ℝ) / (2 : ℝ) ^ (k + k + p)
  let pRand (G : BooleanFunction (((k + k) + 1) + p)) : ℝ :=
    (#(univ.filter fun q : ((BitString k × BitString k) × Bool) × BitString p =>
      G (Fin.append (Fin.append (Fin.append (πP q.1.1.1) q.1.1.2)
        (fun _ : Fin 1 => q.1.2)) q.2) = true) : ℝ) / (2 : ℝ) ^ (k + k + 1 + p)
  have hOrient : ∃ F' : BooleanFunction (((k + k) + 1) + p),
      complexity interpretation (single F') ≤ sF + 1 ∧ γ < pReal F' - pRand F' := by
    rcases le_or_gt 0 (pReal F - pRand F) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hdist
      exact ⟨F, hF.trans (Nat.le_succ _), hdist⟩
    · rw [abs_of_neg hneg] at hdist
      let F' : BooleanFunction (((k + k) + 1) + p) := fun v => !(F v)
      have hF' : complexity interpretation (single F') ≤ sF + 1 := by
        obtain ⟨c, hc, hsize⟩ := complexity_le_iff.1 hF
        have hsc : Synthesis interpretation (inputs (((k + k) + 1) + p)) {F} sF :=
          (Synthesis.circuit (s := inputs (((k + k) + 1) + p)) c (fun i x => x i)
            fun i => ⟨i, rfl⟩).mono
            Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, funext fun x => congrFun (hc x) 0⟩) hsize
        exact Synthesis.complexity_le hsc.not
      have hneg_card : ∀ {α : Type} [Fintype α] (P : α → Bool),
          (#(univ.filter fun a => (!P a) = true) : ℝ) +
            (#(univ.filter fun a => P a = true) : ℝ) = (Fintype.card α : ℝ) := fun {α} _ P => by
        have h1 : (univ.filter fun a : α => (!P a) = true) =
            (univ.filter fun a : α => ¬ (P a = true)) := by
          ext a; simp
        rw [h1]
        have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
          (p := fun a => P a = true)
        have h3 : #(univ.filter fun a : α => ¬ (P a = true)) +
            #(univ.filter fun a : α => P a = true) = Fintype.card α := by
          simpa [add_comm] using h2
        exact_mod_cast h3
      have hpReal_flip : pReal F' = 1 - pReal F := by
        dsimp only [pReal, F']
        have h := hneg_card fun q : (BitString k × BitString k) × BitString p =>
          F (Fin.append (Fin.append (Fin.append (πP q.1.1) q.1.2)
            (fun _ : Fin 1 => q.1.1 ⬝ᵥ q.1.2)) q.2)
        have hcard : (Fintype.card ((BitString k × BitString k) × BitString p) : ℝ) =
            (2 : ℝ) ^ (k + k + p) := by
          simp [pow_add]
        rw [hcard] at h
        rw [eq_sub_iff_add_eq, ← add_div, h, div_self (by positivity)]
      have hpRand_flip : pRand F' = 1 - pRand F := by
        dsimp only [pRand, F']
        have h := hneg_card fun q : ((BitString k × BitString k) × Bool) × BitString p =>
          F (Fin.append (Fin.append (Fin.append (πP q.1.1.1) q.1.1.2)
            (fun _ : Fin 1 => q.1.2)) q.2)
        have hcard : (Fintype.card (((BitString k × BitString k) × Bool) × BitString p) : ℝ) =
            (2 : ℝ) ^ (k + k + 1 + p) := by
          simp [pow_add]
        rw [hcard] at h
        rw [eq_sub_iff_add_eq, ← add_div, h, div_self (by positivity)]
      exact ⟨F', hF', by linarith⟩
  obtain ⟨F', hF', hgap⟩ := hOrient
  let aZ (z : BitString p) : ℝ :=
    (#(univ.filter fun q : BitString k × BitString k =>
      F' (Fin.append (Fin.append (Fin.append (πP q.1) q.2)
        (fun _ : Fin 1 => q.1 ⬝ᵥ q.2)) z) = true) : ℝ) / (2 : ℝ) ^ (k + k)
  let bZ (z : BitString p) : ℝ :=
    (#(univ.filter fun q : (BitString k × BitString k) × Bool =>
      F' (Fin.append (Fin.append (Fin.append (πP q.1.1) q.1.2)
        (fun _ : Fin 1 => q.2)) z) = true) : ℝ) / (2 : ℝ) ^ (k + k + 1)
  have havg_a : pReal F' = (∑ z : BitString p, aZ z) / (2 : ℝ) ^ p := by
    dsimp only [pReal, aZ]
    rw [← Finset.sum_div, div_div, ← pow_add]
    congr 1
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have havg_b : pRand F' = (∑ z : BitString p, bZ z) / (2 : ℝ) ^ p := by
    dsimp only [pRand, bZ]
    rw [← Finset.sum_div, div_div, ← pow_add]
    congr 1
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hex_z : ∃ z : BitString p, γ < aZ z - bZ z := by
    by_contra hall
    push Not at hall
    have hsum : ∑ z : BitString p, (aZ z - bZ z) ≤ (2 : ℝ) ^ p * γ := by
      calc _ ≤ ∑ _z : BitString p, γ := Finset.sum_le_sum fun z _ => hall z
        _ = (2 : ℝ) ^ p * γ := by simp
    rw [havg_a, havg_b, ← sub_div, ← Finset.sum_sub_distrib,
      lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)] at hgap
    linarith
  obtain ⟨z, hz⟩ := hex_z
  let T : BooleanFunction ((k + k) + 1) := fun w => F' (Fin.append w z)
  have hT : complexity interpretation (single T) ≤ sF + 3 := by
    have h1 := complexity_substitute_le (appendInputs z) F'
    have heq : (fun w : BitString ((k + k) + 1) => F' (substitute (appendInputs z) w)) = T := by
      funext w; simp [T]
    rw [heq] at h1; omega
  obtain ⟨P, hP, hadv⟩ := yao_nextBit_predictor πP T hT hz
  exact gl_inverter_of_predictor hγ πP P hP hadv

/-! ### Decomposition of `bmTag`, dot-product circuit size, and tag-flipping circuits -/

/-- Decomposing `bmTag` on a bit string split into `(s, r, extra)`. -/
theorem bmTag_apply_split (π : List Bool → List Bool) (tag : Bool × Bool) {n : ℕ}
    (s r : BitString (n / 2)) (extra : BitString (n - 2 * (n / 2))) :
    let k := n / 2
    let e := n - 2 * k
    have hn : k + k + e = n := by omega
    let x : BitString n := fun i => Fin.append (Fin.append s r) extra (Fin.cast hn.symm i)
    bmTag π tag (List.ofFn x) =
      π (π (List.ofFn s)) ++ List.ofFn r ++ List.ofFn extra ++
        [xor (bitInnerProd (π (List.ofFn s)) (List.ofFn r)) tag.1,
         xor (bitInnerProd (List.ofFn s) (List.ofFn r)) tag.2] := by
  intro k e hn x
  have hx_eq : List.ofFn x = List.ofFn s ++ List.ofFn r ++ List.ofFn extra := by
    have h1 : List.ofFn x = List.ofFn (Fin.append (Fin.append s r) extra) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      rfl
    rw [h1, List.ofFn_fin_append, List.ofFn_fin_append]
  have htake_s : (List.ofFn x).take k = List.ofFn s := by
    rw [hx_eq, List.append_assoc]; exact List.take_left' List.length_ofFn
  have htake_r : ((List.ofFn x).drop k).take k = List.ofFn r := by
    rw [hx_eq, List.append_assoc, List.drop_left' List.length_ofFn]
    exact List.take_left' List.length_ofFn
  have hdrop_e : (List.ofFn x).drop (2 * k) = List.ofFn extra := by
    rw [hx_eq, List.drop_left' (by simp [k, two_mul])]
  rw [bmTag_eq_append List.length_ofFn]
  change π (π ((List.ofFn x).take k)) ++ ((List.ofFn x).drop k).take k ++
      (List.ofFn x).drop (2 * k) ++
      [xor (bitInnerProd (π ((List.ofFn x).take k))
          (((List.ofFn x).drop k).take k)) tag.1,
       xor (bitInnerProd ((List.ofFn x).take k) (((List.ofFn x).drop k).take k)) tag.2] = _
  rw [htake_s, htake_r, hdrop_e]

/-- De Morgan circuit complexity of the `k`-bit inner product over `GF(2)` is at most
`5 * k + 1`. -/
theorem complexity_dotProduct_le (k : ℕ) :
    complexity interpretation (single fun v : BitString (k + k) =>
      (fun i : Fin k => v (Fin.castAdd k i)) ⬝ᵥ (fun i : Fin k => v (Fin.natAdd k i))) ≤
      5 * k + 1 := by
  let fBit (i : Fin k) : BooleanFunction (k + k) :=
    fun v => v (Fin.castAdd k i) && v (Fin.natAdd k i)
  have hfBit (i : Fin k) : Synthesis interpretation (inputs (k + k)) {fBit i} 1 :=
    (Synthesis.of_mem (s := inputs (k + k)) (f := fun v => v (Fin.castAdd k i))
      ⟨Fin.castAdd k i, rfl⟩).and
    (Synthesis.of_mem (s := inputs (k + k)) (f := fun v => v (Fin.natAdd k i))
      ⟨Fin.natAdd k i, rfl⟩)
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have hfold := Synthesis.finset_fold (I := interpretation) (s := inputs (k + k))
    (op := xor) (combineCost := 4)
    (fun f g => by
      have h := (Synthesis.of_mem (s := {f, g}) (f := f) (by simp)).xor
        (Synthesis.of_mem (s := {f, g}) (f := g) (by simp))
      simpa only [Nat.zero_add] using h)
    (indices := (univ : Finset (Fin k)))
    (f := fBit) (cost := fun _ => 1)
    (seed := fun _ => false) (Synthesis.const false)
    (fun i _ => hfBit i)
  have heq : (fun v : BitString (k + k) =>
      (univ : Finset (Fin k)).fold xor false (fun i => fBit i v)) =
      fun v => (fun i : Fin k => v (Fin.castAdd k i)) ⬝ᵥ
        (fun i : Fin k => v (Fin.natAdd k i)) := by
    funext v
    have hgen (s : Finset (Fin k)) : s.fold xor false (fun i => fBit i v) = ∑ i ∈ s, fBit i v := by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih => rw [Finset.fold_insert ha, Finset.sum_insert ha, ih, Bool.add_eq_xor]
    rw [hgen]
    simp only [dotProduct, fBit, Bool.mul_eq_and]
  rw [heq] at hfold
  simpa [Nat.mul_comm] using Synthesis.complexity_le hfold

/-- XOR the final two tag coordinates of an `(n + 2)`-bit string by `t : Bool × Bool`. -/
def flipTag (n : ℕ) (t : Bool × Bool) (w : BitString (n + 2)) : BitString (n + 2) :=
  fun i => if i.val = n then xor (w i) t.1 else if i.val = n + 1 then xor (w i) t.2 else w i

/-- `flipTag n t` is an involution. -/
theorem flipTag_involutive (n : ℕ) (t : Bool × Bool) (w : BitString (n + 2)) :
    flipTag n t (flipTag n t w) = w := by
  funext i
  dsimp only [flipTag]
  split_ifs with h1 h2
  · cases w i <;> cases t.1 <;> rfl
  · cases w i <;> cases t.2 <;> rfl
  · rfl

/-- Applying `flipTag n t` transforms `bmTag π (false, false)` into `bmTag π t`. -/
theorem flipTag_bmTag {π : List Bool → List Bool} (hlen : ∀ x, (π x).length = x.length)
    (n : ℕ) (t : Bool × Bool) (x : BitString n) :
    BitString.ofList (n + 2) (bmTag π t (List.ofFn x)) =
      flipTag n t (BitString.ofList (n + 2) (bmTag π (false, false) (List.ofFn x))) := by
  funext i
  rw [bmTag_eq_append List.length_ofFn, bmTag_eq_append List.length_ofFn]
  dsimp only [flipTag, BitString.ofList]
  set p := π (π ((List.ofFn x).take (n / 2))) ++
    ((List.ofFn x).drop (n / 2)).take (n / 2) ++
    (List.ofFn x).drop (2 * (n / 2))
  have hp_len : p.length = n := by
    simp only [p, List.length_append, hlen, List.length_take, List.length_drop, List.length_ofFn]
    omega
  set b1 := bitInnerProd (π ((List.ofFn x).take (n / 2)))
    (((List.ofFn x).drop (n / 2)).take (n / 2))
  set b2 := bitInnerProd ((List.ofFn x).take (n / 2))
    (((List.ofFn x).drop (n / 2)).take (n / 2))
  change (p ++ [xor b1 t.1, xor b2 t.2]).getD i.val false =
    if i.val = n then xor ((p ++ [xor b1 false, xor b2 false]).getD i.val false) t.1
    else if i.val = n + 1 then xor ((p ++ [xor b1 false, xor b2 false]).getD i.val false) t.2
    else (p ++ [xor b1 false, xor b2 false]).getD i.val false
  split_ifs with h1 h2
  · rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      hp_len, Nat.sub_self]
    simp
  · rw [h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      hp_len, show n + 1 - n = 1 by omega]
    simp
  · have hlt : i.val < p.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt, List.getElem?_append_left hlt]

/-- Absorbing `flipTag n t` into a circuit `D` increases its size by at most `2`. -/
theorem exists_circuit_flipTag {n : ℕ} (t : Bool × Bool) (D : Circuit signature (n + 2) 1) :
    ∃ D' : Circuit signature (n + 2) 1, D'.size ≤ D.size + 2 ∧
      ∀ w : BitString (n + 2),
        D'.eval interpretation w 0 = D.eval interpretation (flipTag n t w) 0 := by
  let wire (i : Fin (n + 2)) : BooleanFunction (n + 2) := fun w => flipTag n t w i
  let cost (i : Fin (n + 2)) : ℕ :=
    (if i = ⟨n, by omega⟩ then 1 else 0) + (if i = ⟨n + 1, by omega⟩ then 1 else 0)
  have hwire (i : Fin (n + 2)) : Synthesis interpretation (inputs (n + 2)) {wire i} (cost i) := by
    have hin : Synthesis interpretation (inputs (n + 2)) {fun w => w i} 0 :=
      Synthesis.of_mem ⟨i, rfl⟩
    by_cases h1 : i.val = n
    · have hi : i = ⟨n, by omega⟩ := Fin.ext h1
      have hcost : 1 ≤ cost i := by simp [cost, hi]
      cases ht1 : t.1
      · refine hin.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_) (by omega)
        funext w; simp [wire, flipTag, h1, ht1]
      · refine hin.not.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_) hcost
        funext w; simp [wire, flipTag, h1, ht1]
    · by_cases h2 : i.val = n + 1
      · have hi : i = ⟨n + 1, by omega⟩ := Fin.ext h2
        have hcost : 1 ≤ cost i := by simp [cost, hi]
        cases ht2 : t.2
        · refine hin.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_) (by omega)
          funext w; simp [wire, flipTag, h2, ht2]
        · refine hin.not.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_) hcost
          funext w; simp [wire, flipTag, h2, ht2]
      · refine hin.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ?_) (Nat.zero_le _)
        funext w; simp [wire, flipTag, h1, h2]
  have hsum_cost : ∑ i : Fin (n + 2), cost i = 2 := by
    simp only [cost, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have h1 : Synthesis interpretation (inputs (n + 2)) (Set.range wire) 2 := by
    have hall := Synthesis.iUnion (I := interpretation) (s := inputs (n + 2))
      (fun i : Fin (n + 2) => {wire i}) cost hwire
    refine hall.mono Set.Subset.rfl (Set.range_subset_iff.2 fun i => Set.mem_iUnion.2 ⟨i, rfl⟩)
      (by omega)
  have h2 : Synthesis interpretation (inputs (n + 2) ∪ Set.range wire)
      {fun w => D.eval interpretation (flipTag n t w) 0} D.size := by
    refine (Synthesis.circuit (s := inputs (n + 2) ∪ Set.range wire) D wire
      (fun i => Or.inr ⟨i, rfl⟩)).mono
      Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, rfl⟩) le_rfl
  obtain ⟨D', hD'comp, hD'size⟩ := complexity_le_iff.1 (Synthesis.complexity_le (h1.trans h2))
  exact ⟨D', by omega, fun w => congrFun (hD'comp w) 0⟩

/-! ### Quantitative Goldreich–Levin and subexponential asymptotic bounds -/

/-- Coarse polynomial-in-`2^K` upper bound on `glCost k K s`. -/
theorem glCost_le_bound (k K s : ℕ) :
    (glCost k K s : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ K) ^ 2 * ((s + 9 : ℕ) : ℝ) := by
  have h1 : glCost k K s ≤ (k + 2) * (2 ^ K) ^ 2 * (s + 9) := by
    set M := 2 ^ K
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hMsub : M - 1 ≤ M := Nat.sub_le M 1
    have hbit : glBitCost K s ≤ M ^ 2 * (s + 9) := by
      dsimp only [glBitCost]
      change (M - 1) * (s + 1) + (2 + (M - 1) * (2 * (M - 1 + 2))) ≤ M ^ 2 * (s + 9)
      have ha : (M - 1) * (s + 1) ≤ M ^ 2 * (s + 1) :=
        Nat.mul_le_mul_right _ (hMsub.trans (by rw [sq]; exact Nat.le_mul_of_pos_left M hM1))
      have hb : (M - 1) * (2 * (M - 1 + 2)) ≤ 6 * M ^ 2 := by
        have h2 : 2 * (M - 1 + 2) ≤ 6 * M := by omega
        calc (M - 1) * (2 * (M - 1 + 2)) ≤ M * (6 * M) := Nat.mul_le_mul hMsub h2
          _ = 6 * M ^ 2 := by ring
      have hc : 2 ≤ 2 * M ^ 2 := by nlinarith [Nat.pow_pos (show 0 < M by omega) (n := 2)]
      have hsum : M ^ 2 * (s + 1) + 6 * M ^ 2 + 2 * M ^ 2 = M ^ 2 * (s + 9) := by ring
      omega
    rw [glCost_eq]
    have h2 : 2 ≤ 2 * M ^ 2 * (s + 9) := by
      have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 : k * glBitCost K s ≤ k * (M ^ 2 * (s + 9)) := Nat.mul_le_mul_left k hbit
    have hring : 2 * M ^ 2 * (s + 9) + k * (M ^ 2 * (s + 9)) = (k + 2) * M ^ 2 * (s + 9) := by ring
    omega
  exact_mod_cast h1

/-- For `0 < α < β` and `0 < c₀`, `C * (n + 1)^D * 2^(A * n^α) ≤ 2^(c₀ * n^β)` eventually. -/
theorem eventually_poly_mul_two_pow_le {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (C A : ℝ) (D : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop,
      C * ((n + 1 : ℕ) : ℝ) ^ D * (2 : ℝ) ^ (A * (n : ℝ) ^ α) ≤
        (2 : ℝ) ^ (c₀ * (n : ℝ) ^ β) := by
  have hβ : 0 < β := hα.trans hαβ
  have hgap : 0 < β - α := sub_pos.2 hαβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C' : ℝ := max C 1
  set A' : ℝ := max A 0
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht_gap : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - α)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  have ht_β : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have hlog_o := (isLittleO_log_rpow_atTop hβ).bound
    (show (0 : ℝ) < c₀ * Real.log 2 / (3 * ((D : ℝ) + 1)) by positivity)
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ (c₀ * Real.log 2 / (3 * ((D : ℝ) + 1))) * (n : ℝ) ^ β := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog_o,
      eventually_ge_atTop 2] with n hn h2
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrn : 0 ≤ (n : ℝ) ^ β := by positivity
    simpa [Real.norm_of_nonneg hln, Real.norm_of_nonneg hrn] using hn
  filter_upwards [hlog_ev,
    ht_gap.eventually (eventually_ge_atTop (3 * A' / c₀ + 1)),
    ht_β.eventually (eventually_ge_atTop
      ((3 * (Real.log C' / Real.log 2 + (D : ℝ))) / c₀ + 1)),
    eventually_ge_atTop 2] with n hln hgap_n hβ_n hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnp1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast; linarith
  have hlog_np1 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 ≤ 1 + Real.log (n : ℝ) / Real.log 2 := by
    have h1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log hnp1_pos hnp1_le
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    have h2 := div_le_div_of_nonneg_right h1 hlog2.le
    rw [add_div, div_self hlog2.ne'] at h2
    exact h2
  have hterm1 : Real.log C' / Real.log 2 + (D : ℝ) ≤ (c₀ / 3) * (n : ℝ) ^ β := by
    have h1 : (3 * (Real.log C' / Real.log 2 + (D : ℝ))) / c₀ ≤ (n : ℝ) ^ β := by linarith
    rw [div_le_iff₀ hc₀] at h1
    linarith
  have hterm2 : (D : ℝ) * (Real.log (n : ℝ) / Real.log 2) ≤ (c₀ / 3) * (n : ℝ) ^ β := by
    have h1 : Real.log (n : ℝ) / Real.log 2 ≤ (c₀ / (3 * ((D : ℝ) + 1))) * (n : ℝ) ^ β := by
      rw [div_le_iff₀ hlog2]
      have : (c₀ / (3 * ((D : ℝ) + 1))) * (n : ℝ) ^ β * Real.log 2 =
          (c₀ * Real.log 2 / (3 * ((D : ℝ) + 1))) * (n : ℝ) ^ β := by ring
      linarith
    have hD_le : (D : ℝ) ≤ (D : ℝ) + 1 := by linarith
    have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    calc (D : ℝ) * (Real.log (n : ℝ) / Real.log 2)
        ≤ (D : ℝ) * ((c₀ / (3 * ((D : ℝ) + 1))) * (n : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left h1 hD_nn
      _ ≤ ((D : ℝ) + 1) * ((c₀ / (3 * ((D : ℝ) + 1))) * (n : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
      _ = (c₀ / 3) * (n : ℝ) ^ β := by
          have : (D : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hterm3 : A' * (n : ℝ) ^ α ≤ (c₀ / 3) * (n : ℝ) ^ β := by
    have hsplit : (n : ℝ) ^ α * (n : ℝ) ^ (β - α) = (n : ℝ) ^ β := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : 3 * A' / c₀ ≤ (n : ℝ) ^ (β - α) := by linarith
    have h2 : 3 * A' ≤ c₀ * (n : ℝ) ^ (β - α) := by
      rw [mul_comm c₀]; exact (div_le_iff₀ hc₀).1 h1
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ α)
    nlinarith
  have hexp : Real.log C' / Real.log 2 + (D : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) +
      A' * (n : ℝ) ^ α ≤ c₀ * (n : ℝ) ^ β := by
    have hD_mul : (D : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) ≤
        (D : ℝ) + (D : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
      have := mul_le_mul_of_nonneg_left hlog_np1 (Nat.cast_nonneg D)
      linarith
    linarith
  have hpow2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have h2C : (2 : ℝ) ^ (Real.log C' / Real.log 2) = C' := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hC'_pos]
  have h2np1 : (2 : ℝ) ^ ((D : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2)) =
      ((n + 1 : ℕ) : ℝ) ^ D := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hnp1_pos, Real.rpow_natCast]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    h2C, h2np1] at hpow2
  have hC_le : C ≤ C' := le_max_left _ _
  have hA_le : (2 : ℝ) ^ (A * (n : ℝ) ^ α) ≤ (2 : ℝ) ^ (A' * (n : ℝ) ^ α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1 : C * ((n + 1 : ℕ) : ℝ) ^ D * (2 : ℝ) ^ (A * (n : ℝ) ^ α) ≤
      C' * ((n + 1 : ℕ) : ℝ) ^ D * (2 : ℝ) ^ (A' * (n : ℝ) ^ α) := by
    have hstep1 : C * ((n + 1 : ℕ) : ℝ) ^ D ≤ C' * ((n + 1 : ℕ) : ℝ) ^ D :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    calc C * ((n + 1 : ℕ) : ℝ) ^ D * (2 : ℝ) ^ (A * (n : ℝ) ^ α)
        ≤ C' * ((n + 1 : ℕ) : ℝ) ^ D * (2 : ℝ) ^ (A * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ ≤ C' * ((n + 1 : ℕ) : ℝ) ^ D * (2 : ℝ) ^ (A' * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hA_le (by positivity)
  exact h1.trans hpow2

end Papers.arxiv_1001_0117
