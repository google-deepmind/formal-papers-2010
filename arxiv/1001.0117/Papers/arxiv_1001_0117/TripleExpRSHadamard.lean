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

public import Papers.arxiv_1001_0117.TripleExpTally
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Reed–Solomon + Hadamard coding and Johnson list-size bound (Section 4)

Self-contained polynomial-time coding primitives and Johnson list-decoding bound used in
`TripleExpAmplify.lean` to prove Lemma `\label{lm:3_4}` (`tm.tex:159-164`).

## Main definitions

* `leastPrimeGe`: least prime `≥ max N 2` (Bertrand's postulate).
* `bitInnerProd`, `polyEvalMod`, `rsHadamardBit`: univariate Reed–Solomon + Hadamard codeword bit.
* `boolSign`: `±1` sign of a Boolean.

## Main results

* `leastPrimeGe_spec`, `computableInPolyTime_leastPrimeGe`.
* `computableInPolyTime_rsHadamardBit`.
* `johnson_list_card_le`: Cauchy–Schwarz Johnson list-size bound.
* `rsHadamard_inner_le`: pairwise correlation bound for distinct truth tables.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Least prime `≥ max N 2` (Bertrand's postulate guarantees `p ≤ 2 * max N 2`). -/
@[expose] def leastPrimeGe (N : ℕ) : ℕ :=
  let M := max N 2
  ((List.range (2 * M + 1)).filter fun q =>
    decide (M ≤ q ∧ 2 ≤ q ∧
      ((List.range q).filter fun d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0)).isEmpty)).getD 0 2

/-- Specification of `leastPrimeGe`: prime, `≥ N`, and `≤ 2 * max N 2`. -/
theorem leastPrimeGe_spec (N : ℕ) :
    (leastPrimeGe N).Prime ∧ N ≤ leastPrimeGe N ∧ leastPrimeGe N ≤ 2 * max N 2 := by
  set M := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hprimTest (q : ℕ) :
      ((List.range q).filter fun d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0)).isEmpty = true ↔
        ∀ d, 2 ≤ d → d * d ≤ q → ¬ d ∣ q := by
    rw [List.isEmpty_iff_length_eq_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp only [List.mem_range, decide_eq_true_eq, not_and, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h d hd2 hdsq hdvd
      have hdq : d < q := by nlinarith
      exact h d hdq hd2 hdsq hdvd
    · intro h d _ hd2 hdsq hdvd
      exact h d hd2 hdsq hdvd
  have hprime_iff (q : ℕ) (hq2 : 2 ≤ q) :
      ((List.range q).filter fun d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0)).isEmpty = true ↔
        q.Prime := by
    rw [hprimTest]
    constructor
    · intro h
      refine Nat.prime_def_lt'.2 ⟨hq2, fun d hd2 hdlt hdvd => ?_⟩
      let e := q / d
      have hde : d * e = q := Nat.mul_div_cancel' hdvd
      have he2 : 2 ≤ e := by
        by_contra hlt
        dsimp only [e] at hlt hde
        rcases hqd : q / d with _ | _ | k
        · rw [hqd] at hde; simp at hde; omega
        · rw [hqd] at hde; simp at hde; omega
        · omega
      have hedvd : e ∣ q := ⟨d, by linarith⟩
      by_cases hle : d ≤ e
      · exact h d hd2 (by nlinarith) hdvd
      · exact h e he2 (by nlinarith) hedvd
    · intro hp d hd2 hdsq hdvd
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith
  obtain ⟨p0, hp0_prime, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul (M - 1) (by omega)
  have hM_le_p0 : M ≤ p0 := by omega
  have hp0_le2M : p0 ≤ 2 * M := by omega
  let L := (List.range (2 * M + 1)).filter fun q =>
    decide (M ≤ q ∧ 2 ≤ q ∧
      ((List.range q).filter fun d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0)).isEmpty)
  have hp0_mem : p0 ∈ L := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.2 (by omega), decide_eq_true ⟨hM_le_p0, hp0_prime.two_le,
      (hprime_iff p0 hp0_prime.two_le).2 hp0_prime⟩⟩
  have hL_ne : L ≠ [] := List.ne_nil_of_mem hp0_mem
  rcases hL : L with _ | ⟨p, rest⟩
  · exact (hL_ne hL).elim
  · have hp_mem : p ∈ L := by rw [hL]; exact List.mem_cons_self
    rw [List.mem_filter] at hp_mem
    obtain ⟨hp_rng, hp_pred⟩ := hp_mem
    rw [List.mem_range] at hp_rng
    rw [decide_eq_true_eq] at hp_pred
    have heq : leastPrimeGe N = p := by
      unfold leastPrimeGe; change L.getD 0 2 = p; rw [hL]; rfl
    rw [heq]
    exact ⟨(hprime_iff p hp_pred.2.1).1 hp_pred.2.2, (le_max_left N 2).trans hp_pred.1, by omega⟩

/-- `leastPrimeGe` is unary polynomial-time computable. -/
theorem computableInPolyTime_leastPrimeGe :
    ComputableInPolyTime leastPrimeGe encUnary encUnary := by
  have hM : ComputableInPolyTime (fun N : ℕ => max N 2) encUnary encUnary := by
    simpa only [Nat.max_def] using ite_decide (unary_le' id' (const 2)) (const 2) id'
  have h2M1 : ComputableInPolyTime (fun N : ℕ => 2 * max N 2 + 1) encUnary encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hM)).prod (const 1))
  have hd_test : ComputableInPolyTime
      (fun qd : ℕ × ℕ => decide (2 ≤ qd.2 ∧ qd.2 * qd.2 ≤ qd.1 ∧ qd.1 % qd.2 = 0))
      (encPair encUnary encUnary) encBool := by
    have hq := fst encUnary encUnary
    have hd := snd encUnary encUnary
    have h1 := unary_le' (const 2) hd
    have h2 := unary_le' (unary_mul.comp (hd.prod hd)) hq
    have h3 := decide_eq'
      (binary_mod.comp ((unary_to_binary.comp hq).prod (unary_to_binary.comp hd))) (const 0)
    exact (bool_and.comp (h1.prod (bool_and.comp (h2.prod h3)))).of_enc_eq fun _ => rfl
  have hisPrime : ComputableInPolyTime
      (fun q : ℕ => ((List.range q).filter fun d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0)).isEmpty)
      encUnary encBool :=
    (listIsEmpty' encUnary).comp
      (filterWithInput (test := fun q d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0))
        (unary_range' id') hd_test)
  have hq_test : ComputableInPolyTime
      (fun Nq : ℕ × ℕ => decide (max Nq.1 2 ≤ Nq.2 ∧ 2 ≤ Nq.2 ∧
        ((List.range Nq.2).filter fun d => decide (2 ≤ d ∧ d * d ≤ Nq.2 ∧ Nq.2 % d = 0)).isEmpty))
      (encPair encUnary encUnary) encBool := by
    have h1 := unary_le' (hM.comp (fst encUnary encUnary)) (snd encUnary encUnary)
    have h2 := unary_le' (const 2) (snd encUnary encUnary)
    have h3 := hisPrime.comp (snd encUnary encUnary)
    exact (bool_and.comp (h1.prod (bool_and.comp (h2.prod h3)))).of_enc_eq fun _ => rfl
  have hfilt := filterWithInput
    (test := fun N q => decide (max N 2 ≤ q ∧ 2 ≤ q ∧
      ((List.range q).filter fun d => decide (2 ≤ d ∧ d * d ≤ q ∧ q % d = 0)).isEmpty))
    (unary_range' h2M1) hq_test
  exact listGetDWithInput hfilt (const 0) 2

/-- Bitwise mod-2 inner product of two bit strings. -/
@[expose] def bitInnerProd (u v : List Bool) : Bool :=
  decide (((List.range u.length).filter fun j => u.getD j false && v.getD j false).length % 2 = 1)

/-- `bitInnerProd u v` equals the parity of matching `true` positions below `m = u.length`. -/
theorem bitInnerProd_eq_decide_filter {u v : List Bool} {m : ℕ} (hm : u.length = m) :
    bitInnerProd u v =
      decide (((List.range m).filter fun j => u.getD j false && v.getD j false).length % 2 = 1) :=
  by subst hm; rfl

/-- `bitInnerProd` is polynomial-time computable. -/
theorem computableInPolyTime_bitInnerProd :
    ComputableInPolyTime (fun p : List Bool × List Bool => bitInnerProd p.1 p.2)
      (encPair encBits encBits) encBool := by
  let encP := encPair encBits encBits
  have hu : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
    fst encBits encBits
  have hv : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
    snd encBits encBits
  have htest : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => q.1.1.getD q.2 false && q.1.2.getD q.2 false)
      (encPair encP encUnary) encBool :=
    bool_and.comp ((bitsGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) false).prod
      (bitsGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) false))
  have hfilt := filterWithInput
    (test := fun (p : List Bool × List Bool) (j : ℕ) => p.1.getD j false && p.2.getD j false)
    (unary_range' (length_bits.comp hu)) htest
  exact decide_eq'
    (binary_mod.comp ((unary_to_binary.comp ((length_list encUnary).comp hfilt)).prod (const 2)))
    (const 1)

/-- Real `±1` sign of a Boolean (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- `(boolSign b) ^ 2 = 1`. -/
theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-- `boolSign a * boolSign b = if a = b then 1 else -1`. -/
theorem boolSign_mul (a b : Bool) : boolSign a * boolSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [boolSign]

private lemma bitInnerProd_ofFn_eq_count {w : ℕ} (u v : BitString w) :
    bitInnerProd (List.ofFn u) (List.ofFn v) =
      decide (#(univ.filter fun j : Fin w => u j && v j) % 2 = 1) := by
  unfold bitInnerProd
  congr 1
  have hcard : ((List.range (List.ofFn u).length).filter fun j =>
      (List.ofFn u).getD j false && (List.ofFn v).getD j false).length =
      #(univ.filter fun j : Fin w => u j && v j) := by
    rw [List.length_ofFn]
    have hnodup : ((List.range w).filter fun j =>
        (List.ofFn u).getD j false && (List.ofFn v).getD j false).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun j hj => ⟨j, by
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact hj.1⟩)
      (fun j hj => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun j hj => ?_)
    · rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      obtain ⟨hjlt, hjand⟩ := hj
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h1 : (List.ofFn u).getD j false = u ⟨j, hjlt⟩ := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hjlt),
          Option.getD_some, List.getElem_ofFn]
      have h2 : (List.ofFn v).getD j false = v ⟨j, hjlt⟩ := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hjlt),
          Option.getD_some, List.getElem_ofFn]
      rw [h1, h2] at hjand
      exact hjand
    · rw [mem_filter] at hj
      refine ⟨j.val, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨j.isLt, ?_⟩
      have h1 : (List.ofFn u).getD j.val false = u j := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
          Option.getD_some, List.getElem_ofFn]
      have h2 : (List.ofFn v).getD j.val false = v j := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
          Option.getD_some, List.getElem_ofFn]
      rw [h1, h2]
      exact hj.2
  rw [hcard]

private lemma sum_bitInnerProd_sign_eq_zero {w : ℕ} {u₁ u₂ : BitString w} (hne : u₁ ≠ u₂) :
    ∑ r : BitString w,
      boolSign (bitInnerProd (List.ofFn u₁) (List.ofFn r)) *
        boolSign (bitInnerProd (List.ofFn u₂) (List.ofFn r)) = 0 := by
  have hex : ∃ j₀ : Fin w, u₁ j₀ ≠ u₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let flip (r : BitString w) : BitString w := Function.update r j₀ (!r j₀)
  have hflip_inv : Function.Involutive flip := by
    intro r; funext j
    by_cases h : j = j₀
    · subst h; simp [flip]
    · simp [flip, h]
  have hneg (r : BitString w) :
      boolSign (bitInnerProd (List.ofFn u₁) (List.ofFn (flip r))) *
        boolSign (bitInnerProd (List.ofFn u₂) (List.ofFn (flip r))) =
      -(boolSign (bitInnerProd (List.ofFn u₁) (List.ofFn r)) *
        boolSign (bitInnerProd (List.ofFn u₂) (List.ofFn r))) := by
    have hpar (u : BitString w) :
        bitInnerProd (List.ofFn u) (List.ofFn (flip r)) =
          (bitInnerProd (List.ofFn u) (List.ofFn r) ^^ u j₀) := by
      rw [bitInnerProd_ofFn_eq_count, bitInnerProd_ofFn_eq_count]
      let S1 := univ.filter fun j : Fin w => u j && flip r j
      let S0 := univ.filter fun j : Fin w => u j && r j
      change decide (S1.card % 2 = 1) = (decide (S0.card % 2 = 1) ^^ u j₀)
      have hrest : S1.erase j₀ = S0.erase j₀ := by
        ext j
        simp only [S1, S0, mem_erase, mem_filter, mem_univ, true_and]
        constructor <;> rintro ⟨hne', h⟩ <;> exact ⟨hne', by simpa [flip, hne'] using h⟩
      cases hu : u j₀
      · have h1 : j₀ ∉ S1 := by simp [S1, hu]
        have h0 : j₀ ∉ S0 := by simp [S0, hu]
        have heq : S1 = S0 := by
          rw [← Finset.erase_eq_of_notMem h1, ← Finset.erase_eq_of_notMem h0, hrest]
        rw [heq]; simp
      · cases hr : r j₀
        · have h1 : j₀ ∈ S1 := by simp [S1, flip, hu, hr]
          have h0 : j₀ ∉ S0 := by simp [S0, hu, hr]
          have hcard : S1.card = S0.card + 1 := by
            have := Finset.card_erase_add_one h1
            rw [hrest, Finset.erase_eq_of_notMem h0] at this
            omega
          rw [hcard, Bool.xor_true]
          rcases Nat.mod_two_eq_zero_or_one S0.card with hm | hm <;> simp [Nat.add_mod, hm]
        · have h1 : j₀ ∉ S1 := by simp [S1, flip, hu, hr]
          have h0 : j₀ ∈ S0 := by simp [S0, hu, hr]
          have hcard : S0.card = S1.card + 1 := by
            have := Finset.card_erase_add_one h0
            rw [← hrest, Finset.erase_eq_of_notMem h1] at this
            omega
          rw [hcard, Bool.xor_true]
          rcases Nat.mod_two_eq_zero_or_one S1.card with hm | hm <;> simp [Nat.add_mod, hm]
    rw [hpar u₁, hpar u₂]
    cases hu1 : u₁ j₀ <;> cases hu2 : u₂ j₀
    · exact absurd (hu1.trans hu2.symm) hj₀
    · cases bitInnerProd (List.ofFn u₁) (List.ofFn r) <;>
        cases bitInnerProd (List.ofFn u₂) (List.ofFn r) <;> norm_num [boolSign]
    · cases bitInnerProd (List.ofFn u₁) (List.ofFn r) <;>
        cases bitInnerProd (List.ofFn u₂) (List.ofFn r) <;> norm_num [boolSign]
    · exact absurd (hu1.trans hu2.symm) hj₀
  set S := ∑ r : BitString w,
    boolSign (bitInnerProd (List.ofFn u₁) (List.ofFn r)) *
      boolSign (bitInnerProd (List.ofFn u₂) (List.ofFn r))
  have hS : S = -S := calc
    S = ∑ r : BitString w,
          boolSign (bitInnerProd (List.ofFn u₁) (List.ofFn (flip r))) *
            boolSign (bitInnerProd (List.ofFn u₂) (List.ofFn (flip r))) :=
      (Fintype.sum_equiv hflip_inv.toPerm _ _ fun _ => rfl).symm
    _ = ∑ r : BitString w,
          -(boolSign (bitInnerProd (List.ofFn u₁) (List.ofFn r)) *
            boolSign (bitInnerProd (List.ofFn u₂) (List.ofFn r))) :=
      Finset.sum_congr rfl fun r _ => hneg r
    _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

private def polyEvalStep (q a : ℕ) (T : List Bool) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if q = 0 then (st.1 + 1, 0, 0)
  else
    let i := st.1
    let acc := st.2.1
    let apow := st.2.2
    (i + 1, if T.getD i false then (acc + apow) % q else acc, (apow * a) % q)

/-- Evaluate the univariate polynomial `∑ i, T[i] * a ^ i mod q`. -/
def polyEvalMod (q a : ℕ) (T : List Bool) : ℕ :=
  ((polyEvalStep q a T)^[T.length] (0, 0, 1 % q)).2.1

private lemma polyEvalStep_spec {q : ℕ} (hq : 0 < q) (a : ℕ) (T : List Bool) :
    ∀ k ≤ T.length,
      let st := (polyEvalStep q a T)^[k] (0, 0, 1 % q)
      st.1 = k ∧ st.2.1 < q ∧ st.2.2 = a ^ k % q ∧
        (st.2.1 : ZMod q) = ∑ i : Fin k, (if T.getD i.val false then (1 : ZMod q) else 0) *
          (a : ZMod q) ^ i.val := by
  intro k hk
  induction k with
  | zero => simp [hq]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    dsimp only [polyEvalStep]
    rw [ite_eq_right (by omega : ¬ q = 0), h1, h3]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · split_ifs
      · exact Nat.mod_lt _ hq
      · exact h2
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
    · dsimp only
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← h4]
      by_cases hb : T.getD k false = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        simp only [one_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow]
      · rw [ite_eq_right hb, ite_eq_right hb]
        simp

private lemma polyEvalMod_spec {q : ℕ} (hq : 0 < q) (a : ℕ) (T : List Bool) :
    polyEvalMod q a T < q ∧
      (polyEvalMod q a T : ZMod q) =
        ∑ i : Fin T.length, (if T[i] then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val := by
  obtain ⟨_, hlt, _, hsum⟩ := polyEvalStep_spec hq a T T.length le_rfl
  unfold polyEvalMod
  refine ⟨hlt, hsum.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  have hget : T.getD i.val false = T[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]; rfl
  rw [hget]

/-- `polyEvalMod` is polynomial-time computable in binary `(q, a)` and truth table `T`. -/
theorem computableInPolyTime_polyEvalMod :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => polyEvalMod p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encBits) encNat := by
  let encIn := encPair (encPair encNat encNat) encBits
  let encSt := encPair encUnary (encPair encNat encNat)
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => polyEvalStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encIn encSt) encSt := by
    let encQ := encPair encIn encSt
    have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => p.1.1.1)
        encQ encNat := (fst encNat encNat).comp ((fst _ encBits).comp (fst encIn encSt))
    have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => p.1.1.2)
        encQ encNat := (snd encNat encNat).comp ((fst _ encBits).comp (fst encIn encSt))
    have hT : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => p.1.2)
        encQ encBits := (snd _ encBits).comp (fst encIn encSt)
    have hi : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => p.2.1)
        encQ encUnary := (fst encUnary _).comp (snd encIn encSt)
    have hacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => p.2.2.1)
        encQ encNat := (fst encNat encNat).comp ((snd encUnary _).comp (snd encIn encSt))
    have hapow : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) => p.2.2.2)
        encQ encNat := (snd encNat encNat).comp ((snd encUnary _).comp (snd encIn encSt))
    have hbit := bitsGetDWithInput hT hi false
    have haddmod := binary_mod.comp ((binary_add.comp (hacc.prod hapow)).prod hq)
    have hacc' : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ × ℕ) =>
          if p.1.2.getD p.2.1 false then (p.2.2.1 + p.2.2.2) % p.1.1.1 else p.2.2.1)
        encQ encNat :=
      ite_decide hbit haddmod hacc
    have hapow' := binary_mod.comp ((binary_mul.comp (hapow.prod ha)).prod hq)
    have hi1 := unary_add.comp (hi.prod (const 1))
    have hbr0 : ComputableInPolyTime _ encQ encSt := hi1.prod ((const 0).prod (const 0))
    have hbr1 := hi1.prod (hacc'.prod hapow')
    exact (ite_decide (decide_eq' hq (const 0)) hbr0 hbr1).of_enc_eq fun _ => rfl
  have hcount : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.length) encIn encUnary :=
    length_bits.comp (snd _ encBits)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (0, 0, 1 % p.1.1)) encIn encSt :=
    (const 0).prod ((const 0).prod
      (binary_mod.comp ((const 1).prod ((fst encNat encNat).comp (fst _ _)))))
  have hsize : PolyBounded (fun p : (ℕ × ℕ) × List Bool => (encIn p).length)
      (fun p => 6 * (encIn p).length + 20) :=
    ((PolyBounded.const 6).mul (id' (encIn := encIn)).polyBounded_length).add (.const 20)
  have hloop := iterateWith_spec (encIn := encIn) (encPar := encIn) (encState := encSt)
    (par := id) (count := fun p => p.2.length) (init := fun p => (0, 0, 1 % p.1.1))
    (step := fun p st => polyEvalStep p.1.1 p.1.2 p.2 st)
    id' hcount hinit hstep
    (fun p i st => st.1 = i ∧ st.2.1 ≤ p.1.1 ∧ st.2.2 ≤ p.1.1 + 1)
    (fun p => ⟨rfl, Nat.zero_le _, by
      rcases Nat.eq_zero_or_pos p.1.1 with h0 | hpos
      · simp [h0]
      · exact (Nat.mod_lt 1 hpos).le.trans (Nat.le_succ _)⟩)
    (fun p i st _ hinv => by
      dsimp only [polyEvalStep, id]
      by_cases hq0 : p.1.1 = 0
      · rw [ite_eq_left hq0]; exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩
      · rw [ite_eq_right hq0]
        have hpos : 0 < p.1.1 := Nat.pos_of_ne_zero hq0
        refine ⟨by omega, ?_, (Nat.mod_lt _ hpos).le.trans (Nat.le_succ _)⟩
        split_ifs
        · exact (Nat.mod_lt _ hpos).le
        · exact hinv.2.1)
    hsize
    (fun p i st hi hinv => by
      have hlen_nat : ∀ a b : ℕ, a ≤ b + 1 → (encNat a).length ≤ (encNat b).length + 2 := by
        intro a b hab
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        have h1 : a ≤ 2 * b + 1 := by omega
        have h2 : a.size ≤ (2 * b + 1).size := Nat.size_le_size h1
        have h3 : (2 * b + 1).size ≤ b.size + 1 := by
          rw [Nat.size_le]
          have hb : b < 2 ^ b.size := Nat.size_le.1 le_rfl
          rw [pow_succ, mul_two]; omega
        omega
      have hl1 := hlen_nat st.2.1 p.1.1 (hinv.2.1.trans (Nat.le_succ _))
      have hl2 := hlen_nat st.2.2 p.1.1 hinv.2.2
      simp only [encSt, encIn, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega)
  exact (fst encNat encNat).comp ((snd encUnary _).comp hloop.1)

/-- The RS + Hadamard codeword bit of truth table `T` at query `z`. -/
@[expose] def rsHadamardBit (q w : ℕ) (T z : List Bool) : Bool :=
  let a := lexVal (z.take (2 * w)) % q
  let r := (z.drop (2 * w)).take w
  let v := bitsOfLexVal w (polyEvalMod q a T)
  bitInnerProd v r

/-- `rsHadamardBit` is polynomial-time computable. -/
theorem computableInPolyTime_rsHadamardBit :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => rsHadamardBit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encUnary) (encPair encBits encBits)) encBool := by
  let encP := encPair (encPair encNat encUnary) (encPair encBits encBits)
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.1) encP encNat :=
    (fst encNat encUnary).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.2)
      encP encUnary := (snd encNat encUnary).comp (fst _ _)
  have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.2.1)
      encP encBits := (fst encBits encBits).comp (snd _ _)
  have hz : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.2.2)
      encP encBits := (snd encBits encBits).comp (snd _ _)
  have h2w := unary_mul.comp ((const 2).prod hw)
  have ha := binary_mod.comp
    ((computableInPolyTime_lexVal_binary.comp (bitsTakeWithInput hz h2w)).prod hq)
  have hr := bitsTakeWithInput (bitsDropWithInput hz h2w) hw
  have hval := computableInPolyTime_polyEvalMod.comp ((hq.prod ha).prod hT)
  have hv := computableInPolyTime_bitsOfLexVal.comp (hw.prod hval)
  exact computableInPolyTime_bitInnerProd.comp (hv.prod hr)

/-- Cauchy–Schwarz Johnson list-size bound: if every codeword in `S` correlates with `g` by at
least `η > 0` and every distinct pair in `S` has inner product at most `ρ` with `2 * ρ ≤ η ^ 2`,
then `#S ≤ 2 / η ^ 2`. -/
theorem johnson_list_card_le {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset ι) (g : Ω → Bool) (C : ι → Ω → Bool) {η ρ : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ η ^ 2)
    (hcorr : ∀ x ∈ S, η ≤ (∑ ω : Ω, boolSign (g ω) * boolSign (C x ω)) / (Fintype.card Ω : ℝ))
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (∑ ω : Ω, boolSign (C x ω) * boolSign (C y ω)) / (Fintype.card Ω : ℝ) ≤ ρ) :
    (#S : ℝ) ≤ 2 / η ^ 2 := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set L : ℝ := (#S : ℝ)
  have hLnn : 0 ≤ L := Nat.cast_nonneg _
  have hsum_lo : L * η ≤ (∑ ω : Ω, boolSign (g ω) * ∑ x ∈ S, boolSign (C x ω)) / N := by
    have h1 : L * η ≤ ∑ x ∈ S, (∑ ω : Ω, boolSign (g ω) * boolSign (C x ω)) / N := by
      calc L * η = ∑ _x ∈ S, η := by simp [L]
        _ ≤ ∑ x ∈ S, (∑ ω : Ω, boolSign (g ω) * boolSign (C x ω)) / N :=
            Finset.sum_le_sum fun x hx => hcorr x hx
    rw [← Finset.sum_div] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
  have hcs : (∑ ω : Ω, boolSign (g ω) * ∑ x ∈ S, boolSign (C x ω)) ^ 2 ≤
      N * ∑ ω : Ω, (∑ x ∈ S, boolSign (C x ω)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ω : Ω => boolSign (g ω))
      (fun ω : Ω => ∑ x ∈ S, boolSign (C x ω))
    have h1 : ∑ ω : Ω, boolSign (g ω) ^ 2 = N := by
      simp [boolSign_sq, N]
    rwa [h1] at h
  have hsq_lo : L ^ 2 * η ^ 2 ≤ (∑ ω : Ω, (∑ x ∈ S, boolSign (C x ω)) ^ 2) / N := by
    have h1 : (L * η) ^ 2 ≤ ((∑ ω : Ω, boolSign (g ω) * ∑ x ∈ S, boolSign (C x ω)) / N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_lo 2
    rw [mul_pow, div_pow] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hNpos]
    calc (∑ ω : Ω, boolSign (g ω) * ∑ x ∈ S, boolSign (C x ω)) ^ 2 * N
        ≤ (N * ∑ ω : Ω, (∑ x ∈ S, boolSign (C x ω)) ^ 2) * N :=
          mul_le_mul_of_nonneg_right hcs hNpos.le
      _ = (∑ ω : Ω, (∑ x ∈ S, boolSign (C x ω)) ^ 2) * N ^ 2 := by ring
  have hsq_hi : (∑ ω : Ω, (∑ x ∈ S, boolSign (C x ω)) ^ 2) / N ≤ L + L ^ 2 * ρ := by
    have hexpand : ∑ ω : Ω, (∑ x ∈ S, boolSign (C x ω)) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S, ∑ ω : Ω, boolSign (C x ω) * boolSign (C y ω) := by
      trans ∑ ω : Ω, ∑ x ∈ S, ∑ y ∈ S, boolSign (C x ω) * boolSign (C y ω)
      · refine Finset.sum_congr rfl fun ω _ => ?_
        rw [sq, Finset.sum_mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hexpand, Finset.sum_div]
    have hsplit : ∀ x ∈ S,
        (∑ y ∈ S, ∑ ω : Ω, boolSign (C x ω) * boolSign (C y ω)) / N ≤ 1 + L * ρ := by
      intro x hx
      rw [Finset.sum_div]
      calc ∑ y ∈ S, (∑ ω : Ω, boolSign (C x ω) * boolSign (C y ω)) / N
          ≤ ∑ y ∈ S, (if y = x then (1 : ℝ) else ρ) := by
            refine Finset.sum_le_sum fun y hy => ?_
            by_cases hyx : y = x
            · subst hyx
              simp only [↓reduceIte, boolSign_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one]
              rw [show (Fintype.card Ω : ℝ) = N from rfl, div_self hNpos.ne']
            · simp only [hyx, ↓reduceIte]
              exact hpair x hx y hy (Ne.symm hyx)
        _ = 1 + (L - 1) * ρ := by
            rw [← Finset.add_sum_erase _ _ hx]
            simp only [↓reduceIte]
            have hsum_er : ∑ y ∈ S.erase x, (if y = x then (1 : ℝ) else ρ) =
                ((S.erase x).card : ℝ) * ρ := by
              rw [Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy)]
              simp
            rw [hsum_er, Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩),
              Nat.cast_one]
        _ ≤ 1 + L * ρ := by nlinarith
    calc ∑ x ∈ S, (∑ y ∈ S, ∑ ω : Ω, boolSign (C x ω) * boolSign (C y ω)) / N
        ≤ ∑ _x ∈ S, (1 + L * ρ) := Finset.sum_le_sum hsplit
      _ = L + L ^ 2 * ρ := by simp [L]; ring
  have hcomb : L ^ 2 * (η ^ 2 / 2) ≤ L := by nlinarith
  by_cases hL0 : L = 0
  · rw [hL0]; positivity
  · have hLpos : 0 < L := lt_of_le_of_ne hLnn (Ne.symm hL0)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < η ^ 2)]
    nlinarith

/-- Pairwise correlation bound for distinct truth tables under `rsHadamardBit`. -/
theorem rsHadamard_inner_le {m q w n : ℕ} (hq : q.Prime) (hw : w = Nat.log 2 q + 1)
    (h3w : 3 * w ≤ n) {T₁ T₂ : List Bool}
    (hT1 : T₁.length = 2 ^ m) (hT2 : T₂.length = 2 ^ m) (hne : T₁ ≠ T₂) :
    (∑ z : BitString n,
      boolSign (rsHadamardBit q w T₁ (List.ofFn z)) *
        boolSign (rsHadamardBit q w T₂ (List.ofFn z))) / (2 : ℝ) ^ n ≤
      (2 : ℝ) ^ m * ((1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hqpos : 0 < q := hq.pos
  have hq_lt_2w : q < 2 ^ w := by rw [hw]; exact Nat.lt_pow_succ_log_self one_lt_two q
  let splitEquiv : BitString n ≃ BitString (2 * w) × BitString w × BitString (n - 3 * w) :=
    { toFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩,
         fun j => z ⟨2 * w + j.val, by omega⟩,
         fun t => z ⟨3 * w + t.val, by omega⟩)
      invFun := fun p i =>
        if h1 : i.val < 2 * w then p.1 ⟨i.val, h1⟩
        else if h2 : i.val < 3 * w then p.2.1 ⟨i.val - 2 * w, by omega⟩
        else p.2.2 ⟨i.val - 3 * w, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h1 : i.val < 2 * w
        · simp [h1]
        · by_cases h2 : i.val < 3 * w
          · simp [h1, h2, show 2 * w + (i.val - 2 * w) = i.val by omega]
          · simp [h1, h2, show 3 * w + (i.val - 3 * w) = i.val by omega]
      right_inv := fun ⟨a, r, t⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.isLt]
        · funext j
          simp [show ¬ (2 * w + j.val < 2 * w) by omega, show 2 * w + j.val < 3 * w by omega]
        · funext u
          simp [show ¬ (3 * w + u.val < 2 * w) by omega, show ¬ (3 * w + u.val < 3 * w) by omega] }
  have hbit_eq (T : List Bool) (aRaw : BitString (2 * w)) (r : BitString w)
      (tail : BitString (n - 3 * w)) :
      rsHadamardBit q w T (List.ofFn (splitEquiv.symm (aRaw, r, tail))) =
        bitInnerProd (bitsOfLexVal w (polyEvalMod q (lexVal (List.ofFn aRaw) % q) T))
          (List.ofFn r) := by
    have htake : (List.ofFn (splitEquiv.symm (aRaw, r, tail))).take (2 * w) = List.ofFn aRaw := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      simp only [List.length_ofFn] at hj2
      simp [splitEquiv, hj2]
    have hdrop : ((List.ofFn (splitEquiv.symm (aRaw, r, tail))).drop (2 * w)).take w =
        List.ofFn r := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      simp only [List.length_ofFn] at hj2
      simp [splitEquiv, show ¬ (2 * w + j < 2 * w) by omega, show 2 * w + j < 3 * w by omega]
    simp only [rsHadamardBit, htake, hdrop]
  let P : Polynomial (ZMod q) :=
    ∑ i : Fin (2 ^ m),
      Polynomial.monomial i.val
        ((if T₁.getD i.val false then (1 : ZMod q) else 0) -
         (if T₂.getD i.val false then (1 : ZMod q) else 0))
  have hP_eval (a : ℕ) :
      P.eval (a : ZMod q) = (polyEvalMod q a T₁ : ZMod q) - (polyEvalMod q a T₂ : ZMod q) := by
    have h1 := (polyEvalMod_spec hqpos a T₁).2
    have h2 := (polyEvalMod_spec hqpos a T₂).2
    have hsum1 : (polyEvalMod q a T₁ : ZMod q) =
        ∑ i : Fin (2 ^ m),
          (if T₁.getD i.val false then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val := by
      rw [h1]
      refine Fintype.sum_equiv (finCongr hT1) _ _ fun i => ?_
      have hget : T₁.getD i.val false = T₁[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]; rfl
      change (if T₁[i] = true then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val =
        (if T₁.getD i.val false = true then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val
      rw [hget]
    have hsum2 : (polyEvalMod q a T₂ : ZMod q) =
        ∑ i : Fin (2 ^ m),
          (if T₂.getD i.val false then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val := by
      rw [h2]
      refine Fintype.sum_equiv (finCongr hT2) _ _ fun i => ?_
      have hget : T₂.getD i.val false = T₂[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]; rfl
      change (if T₂[i] = true then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val =
        (if T₂.getD i.val false = true then (1 : ZMod q) else 0) * (a : ZMod q) ^ i.val
      rw [hget]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, sub_mul]
  have hP_ne : P ≠ 0 := by
    have hex : ∃ i : Fin (2 ^ m), T₁.getD i.val false ≠ T₂.getD i.val false := by
      by_contra hall
      push Not at hall
      apply hne
      refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
      have := hall ⟨j, by omega⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at this
    obtain ⟨i₀, hi₀⟩ := hex
    intro hP0
    have hcoeff : P.coeff i₀.val = 0 := by rw [hP0]; simp
    have hcalc : P.coeff i₀.val =
        (if T₁.getD i₀.val false then (1 : ZMod q) else 0) -
        (if T₂.getD i₀.val false then (1 : ZMod q) else 0) := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        exact Polynomial.coeff_monomial_of_ne _ (Fin.val_ne_of_ne hj.symm)
      · intro h; exact (h (mem_univ _)).elim
    rw [hcalc] at hcoeff
    cases h1 : T₁.getD i₀.val false <;> cases h2 : T₂.getD i₀.val false
    · exact hi₀ (h1.trans h2.symm)
    · rw [h1, h2] at hcoeff
      simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_eq_zero] at hcoeff
      exact one_ne_zero hcoeff
    · rw [h1, h2] at hcoeff
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    · exact hi₀ (h1.trans h2.symm)
  have hP_deg : P.natDegree ≤ 2 ^ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans i.isLt.le
  let badZMod : Finset (ZMod q) := univ.filter fun a => P.eval a = 0
  have hbadZMod_card : badZMod.card ≤ 2 ^ m := by
    have hsub : badZMod ⊆ P.roots.toFinset := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact (mem_filter.1 ha).2
    exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans hP_deg))
  let badA : Finset (BitString (2 * w)) :=
    univ.filter fun aRaw =>
      polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₁ =
        polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₂
  have hbadA_card : badA.card ≤ 2 ^ m * (2 ^ (2 * w) / q + 1) := by
    have hfib (r0 : ZMod q) :
        (badA.filter fun aRaw => ((lexVal (List.ofFn aRaw) % q : ℕ) : ZMod q) = r0).card ≤
          2 ^ (2 * w) / q + 1 := by
      have hinj : Set.InjOn (fun aRaw : BitString (2 * w) => lexVal (List.ofFn aRaw) / q)
          ((badA.filter fun aRaw => ((lexVal (List.ofFn aRaw) % q : ℕ) : ZMod q) = r0) :
            Set (BitString (2 * w))) := by
        intro a1 ha1 a2 ha2 hdiv
        have hr1 := (mem_filter.1 (mem_coe.1 ha1)).2
        have hr2 := (mem_filter.1 (mem_coe.1 ha2)).2
        have hmod_eq : lexVal (List.ofFn a1) % q = lexVal (List.ofFn a2) % q := by
          have hcast : ((lexVal (List.ofFn a1) % q : ℕ) : ZMod q) =
              ((lexVal (List.ofFn a2) % q : ℕ) : ZMod q) := hr1.trans hr2.symm
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hqpos),
            Nat.mod_eq_of_lt (Nat.mod_lt _ hqpos)] at hv
          exact hv
        have hlex_eq : lexVal (List.ofFn a1) = lexVal (List.ofFn a2) := by
          dsimp only at hdiv
          have h1 := Nat.div_add_mod (lexVal (List.ofFn a1)) q
          have h2 := Nat.div_add_mod (lexVal (List.ofFn a2)) q
          rw [hdiv] at h1
          omega
        have hlist : List.ofFn a1 = List.ofFn a2 := by
          have h1 := bitsOfLexVal_lexVal (List.ofFn a1)
          have h2 := bitsOfLexVal_lexVal (List.ofFn a2)
          rw [List.length_ofFn] at h1 h2
          rw [← h1, hlex_eq, h2]
        funext i
        have := congrArg (fun l : List Bool => l[i.val]?) hlist
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
          List.getElem_ofFn, List.getElem_ofFn] at this
        exact Option.some.inj this
      have hmaps : Set.MapsTo (fun aRaw : BitString (2 * w) => lexVal (List.ofFn aRaw) / q)
          ((badA.filter fun aRaw => ((lexVal (List.ofFn aRaw) % q : ℕ) : ZMod q) = r0) :
            Set (BitString (2 * w)))
          (Finset.range (2 ^ (2 * w) / q + 1) : Set ℕ) := by
        intro aRaw _
        rw [mem_coe, Finset.mem_range]
        have hlt : lexVal (List.ofFn aRaw) < 2 ^ (2 * w) := by
          simpa [List.length_ofFn] using lexVal_lt (List.ofFn aRaw)
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have hmaps_z : ∀ aRaw ∈ badA, ((lexVal (List.ofFn aRaw) % q : ℕ) : ZMod q) ∈ badZMod := by
      intro aRaw ha
      rw [mem_filter] at ha ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hP_eval, ha.2, sub_self]
    have hcard_eq : badA.card = ∑ r0 ∈ badZMod,
        (badA.filter fun aRaw => ((lexVal (List.ofFn aRaw) % q : ℕ) : ZMod q) = r0).card :=
      Finset.card_eq_sum_card_fiberwise hmaps_z
    rw [hcard_eq]
    calc ∑ r0 ∈ badZMod,
          (badA.filter fun aRaw => ((lexVal (List.ofFn aRaw) % q : ℕ) : ZMod q) = r0).card
        ≤ ∑ _r0 ∈ badZMod, (2 ^ (2 * w) / q + 1) := Finset.sum_le_sum fun r0 _ => hfib r0
      _ = badZMod.card * (2 ^ (2 * w) / q + 1) := by simp
      _ ≤ 2 ^ m * (2 ^ (2 * w) / q + 1) := Nat.mul_le_mul_right _ hbadZMod_card
  have hsum_eq :
      ∑ z : BitString n,
        boolSign (rsHadamardBit q w T₁ (List.ofFn z)) *
          boolSign (rsHadamardBit q w T₂ (List.ofFn z)) =
      (2 : ℝ) ^ (n - 3 * w) * ∑ aRaw : BitString (2 * w),
        ∑ r : BitString w,
          boolSign (bitInnerProd (bitsOfLexVal w (polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₁))
            (List.ofFn r)) *
          boolSign (bitInnerProd (bitsOfLexVal w (polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₂))
            (List.ofFn r)) := by
    rw [← Fintype.sum_equiv splitEquiv.symm _ _ fun _ => rfl]
    simp only [hbit_eq, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun aRaw _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hsum_eq]
  have hinner (aRaw : BitString (2 * w)) :
      ∑ r : BitString w,
        boolSign (bitInnerProd (bitsOfLexVal w (polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₁))
          (List.ofFn r)) *
        boolSign (bitInnerProd (bitsOfLexVal w (polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₂))
          (List.ofFn r)) = if aRaw ∈ badA then (2 : ℝ) ^ w else 0 := by
    set v₁ := polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₁
    set v₂ := polyEvalMod q (lexVal (List.ofFn aRaw) % q) T₂
    by_cases h : aRaw ∈ badA
    · have hv : v₁ = v₂ := (mem_filter.1 h).2
      simp only [h, ↓reduceIte, hv, boolSign_mul, Finset.sum_const, Finset.card_univ,
        BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · have hv : v₁ ≠ v₂ := fun heq => h (mem_filter.2 ⟨mem_univ _, heq⟩)
      simp only [h, ↓reduceIte]
      let u₁ : BitString w := BitString.ofList w (bitsOfLexVal w v₁)
      let u₂ : BitString w := BitString.ofList w (bitsOfLexVal w v₂)
      have hu1 : List.ofFn u₁ = bitsOfLexVal w v₁ := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        simp only [u₁, BitString.ofList, List.getElem_ofFn, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hj2, Option.getD_some]
      have hu2 : List.ofFn u₂ = bitsOfLexVal w v₂ := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        simp only [u₂, BitString.ofList, List.getElem_ofFn, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hj2, Option.getD_some]
      have hune : u₁ ≠ u₂ := by
        intro heq
        have hlist : bitsOfLexVal w v₁ = bitsOfLexVal w v₂ := by rw [← hu1, ← hu2, heq]
        have hlt1 : v₁ < 2 ^ w := (polyEvalMod_spec hqpos _ T₁).1.trans hq_lt_2w
        have hlt2 : v₂ < 2 ^ w := (polyEvalMod_spec hqpos _ T₂).1.trans hq_lt_2w
        have := congrArg lexVal hlist
        rw [lexVal_bitsOfLexVal hlt1, lexVal_bitsOfLexVal hlt2] at this
        exact hv this
      simpa only [hu1, hu2] using sum_bitInnerProd_sign_eq_zero hune
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 3 * w) * ((2 : ℝ) ^ (2 * w) * (2 : ℝ) ^ w) := by
    rw [← pow_add, ← pow_add, show n - 3 * w + (2 * w + w) = n by omega]
  rw [h2n]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (n - 3 * w) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (2 * w) := by positivity
  have hsimp : (2 : ℝ) ^ (n - 3 * w) * ((badA.card : ℝ) * (2 : ℝ) ^ w) /
      ((2 : ℝ) ^ (n - 3 * w) * ((2 : ℝ) ^ (2 * w) * (2 : ℝ) ^ w)) =
      (badA.card : ℝ) / (2 : ℝ) ^ (2 * w) := by
    field_simp
  rw [hsimp, div_le_iff₀ hpos3]
  have hcard_r : (badA.card : ℝ) ≤ (2 : ℝ) ^ m * (((2 ^ (2 * w) / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast hbadA_card
  have hdiv_r : ((2 ^ (2 * w) / q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * w) / (q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.2 hqpos)]
    exact_mod_cast Nat.div_mul_le_self (2 ^ (2 * w)) q
  have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  calc (badA.card : ℝ) ≤ (2 : ℝ) ^ m * (((2 ^ (2 * w) / q : ℕ) : ℝ) + 1) := hcard_r
    _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (2 * w) / (q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h2m_nn
    _ = (2 : ℝ) ^ m * ((1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w)) * (2 : ℝ) ^ (2 * w) := by
        field_simp

end Papers.arxiv_1001_0117
