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
public import Papers.arxiv_1001_0117.LengthIncreasingHyp2
public import Papers.arxiv_1001_0117.LengthIncreasingHyp3
public import Papers.arxiv_1001_0117.OWPHardLang
public import Papers.arxiv_1001_0117.TuringVsManyOne
import Papers.arxiv_1001_0117.TripleExpTally
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unconditional non-degenerate witnesses for `arXiv:1001.0117`

Provides unconditional, non-degenerate joint-hypothesis witnesses for the local complexity,
reduction, 2-approximability, circuit-security, sparsity, advice, tally, and language definitions
introduced in `Defs` and Sections 2–4.

## Main results

* `witness_li_reductions`: `f(x) = false :: x` witnesses `LengthIncreasing`, `PolyBoundedFn`,
  `PPolyComputableFn`, `QPComputableFn`, `PPolyLIReducible`, and `QPLIReducible` on `zeroStar`.
* `witness_twoApprox`: explicit non-trivial language witnessing `TwoApproximatesAt`,
  `IsTwoApproximable`, and `IsIOLengthwiseTwoApproximable`.
* `witness_isCircuitSecureAt`: non-vacuous witness for `IsCircuitSecureAt` on 2-bit parity.
* `witness_isSparselyManyOne`: witness for `IsSparselyManyOne (1 / 2) id n` for all `n`.
* `witness_EEELog`: `zeroStar ∈ EEELog`.
* `witness_andTupleLang`, `witness_tallyBlock_and_tallyEncode`, `witness_owpHardLang_and_bmTag`,
  `witness_hyp2_and_majThree`: non-degenerate membership and non-membership witnesses for the
  constructed languages.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Finset Filter Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- `zeroStar` is non-degenerate: it contains `[false, false]` and omits `[true, false]`. -/
theorem witness_zeroStar_nondegenerate :
    [false, false] ∈ zeroStar ∧ [true, false] ∉ zeroStar := by
  constructor
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb; exact hb
  · intro h; have := h true (by simp); cases this

/-- `f x = false :: x` simultaneously witnesses `LengthIncreasing`, `PolyBoundedFn`,
`PPolyComputableFn`, `QPComputableFn`, `PPolyLIReducible`, and `QPLIReducible` on the
non-degenerate language `zeroStar`. -/
theorem witness_li_reductions :
    let f : List Bool → List Bool := fun x => false :: x
    LengthIncreasing f ∧ PolyBoundedFn f ∧ PPolyComputableFn f ∧ QPComputableFn f ∧
      PPolyLIReducible zeroStar zeroStar ∧ QPLIReducible zeroStar zeroStar := by
  intro f
  have hli : LengthIncreasing f := fun x => by simp [f]
  have hpb : PolyBoundedFn f := ⟨Polynomial.X + 1, fun x => by simp [f]⟩
  have hpoly : ComputableInPolyTime f encBits encBits := bitsAppend (const [false]) id'
  have hpp : PPolyComputableFn f := by
    refine ⟨fun _ => [], PolynomiallyBounded.const 0, fun p => false :: p.2,
      bitsAppend (const [false]) (snd encBits encBits), fun _ => rfl⟩
  have hqp : QPComputableFn f := by
    obtain ⟨T, S, hT, hS, hO⟩ := hpoly.exists_computableInO
    obtain ⟨cT, dT, hT_le⟩ := hT.exists_le
    obtain ⟨C, ⟨kM, QM, _, tmM, htmM⟩, _⟩ := hO
    have hts : ComputableInTimeAndSpace f encBits encBits
        (fun w => C * (cT * (w.length + 1) ^ dT + 1))
        (fun w => C * (S w + 1)) := by
      refine ⟨kM, QM, inferInstance, tmM, fun w => ?_⟩
      refine ⟨(htmM w).1, (htmM w).2.1.mono ?_, (htmM w).2.2⟩
      exact Nat.mul_le_mul_left C (Nat.add_le_add_right (hT_le w) 1)
    obtain ⟨c_lin, hlin⟩ := hts.exists_space_linear
    have hpoly_qp : ∃ K : ℕ, ∀ n : ℕ,
        C * (cT * (n + 1) ^ dT + 1) ≤ K * 2 ^ (Nat.log 2 (n + 2)) ^ 2 + K := by
      have hdom : ∃ M : ℕ,
          ∀ n : ℕ, C * cT * (n + 1) ^ dT ≤ M * 2 ^ (Nat.log 2 (n + 2)) ^ 2 + M := by
        have h1 : ∀ n : ℕ, n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := fun n =>
          (by omega : n + 1 ≤ n + 2).trans (Nat.lt_pow_succ_log_self one_lt_two (n + 2)).le
        let N₀ := 2 * dT + 2
        refine ⟨C * cT * (2 ^ (N₀ + 1)) ^ dT + 1, fun n => ?_⟩
        by_cases h : Nat.log 2 (n + 2) ≤ N₀
        · have hn : n + 1 ≤ 2 ^ (N₀ + 1) :=
            (h1 n).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hpow : C * cT * (n + 1) ^ dT ≤ C * cT * (2 ^ (N₀ + 1)) ^ dT :=
            Nat.mul_le_mul_left (C * cT) (Nat.pow_le_pow_left hn dT)
          omega
        · push Not at h
          have hlog_ge : 2 * dT + 2 < Nat.log 2 (n + 2) := h
          have hexp : (Nat.log 2 (n + 2) + 1) * dT ≤ (Nat.log 2 (n + 2)) ^ 2 := by
            have h2 : Nat.log 2 (n + 2) + 1 ≤ 2 * Nat.log 2 (n + 2) := by omega
            have h3 : 2 * dT ≤ Nat.log 2 (n + 2) := by omega
            calc (Nat.log 2 (n + 2) + 1) * dT
                ≤ (2 * Nat.log 2 (n + 2)) * dT := Nat.mul_le_mul_right dT h2
              _ = Nat.log 2 (n + 2) * (2 * dT) := by ring
              _ ≤ Nat.log 2 (n + 2) * Nat.log 2 (n + 2) := Nat.mul_le_mul_left _ h3
              _ = (Nat.log 2 (n + 2)) ^ 2 := by rw [sq]
          have hpow : (n + 1) ^ dT ≤ 2 ^ (Nat.log 2 (n + 2)) ^ 2 := by
            calc (n + 1) ^ dT
                ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ dT := Nat.pow_le_pow_left (h1 n) dT
              _ = 2 ^ ((Nat.log 2 (n + 2) + 1) * dT) := (pow_mul _ _ _).symm
              _ ≤ 2 ^ (Nat.log 2 (n + 2)) ^ 2 := Nat.pow_le_pow_right (by norm_num) hexp
          have hmul : C * cT ≤ C * cT * (2 ^ (N₀ + 1)) ^ dT + 1 :=
            (Nat.le_mul_of_pos_right (C * cT) (Nat.one_le_pow _ _ Nat.one_le_two_pow)).trans
              (Nat.le_succ _)
          exact (Nat.mul_le_mul hmul hpow).trans (Nat.le_add_right _ _)
      obtain ⟨M, hM⟩ := hdom
      refine ⟨M + C + 1, fun n => ?_⟩
      have h1 := hM n
      have hring : C * (cT * (n + 1) ^ dT + 1) = C * cT * (n + 1) ^ dT + C := by ring
      have hmul : M * 2 ^ (Nat.log 2 (n + 2)) ^ 2 ≤
          (M + C + 1) * 2 ^ (Nat.log 2 (n + 2)) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨K, hK⟩ := hpoly_qp
    refine ⟨2, K, K, fun n => c_lin * (K * 2 ^ (Nat.log 2 (n + 2)) ^ 2 + K) + c_lin, ?_⟩
    obtain ⟨k2, Q2, _, tm2, htm2⟩ := hlin
    refine ⟨k2, Q2, inferInstance, tm2, fun w => ?_⟩
    have htw : C * (cT * (w.length + 1) ^ dT + 1) ≤ K * 2 ^ (Nat.log 2 (w.length + 2)) ^ 2 + K :=
      hK w.length
    refine ⟨(htm2 w).1, (htm2 w).2.1.mono htw, (htm2 w).2.2.mono ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c_lin htw) c_lin
  have hred : ∀ x : List Bool, x ∈ zeroStar ↔ f x ∈ zeroStar := by
    intro x
    simp [f, mem_zeroStar]
  exact ⟨hli, hpb, hpp, hqp, ⟨f, hpp, hli, hred⟩, ⟨f, hqp, hpb, hli, hred⟩⟩

/-- Non-trivial language `{w | w.getD 0 false = true}` witnesses `TwoApproximatesAt`,
`IsTwoApproximable`, and `IsIOLengthwiseTwoApproximable`. -/
theorem witness_twoApprox :
    let A : Set (List Bool) := {w | w.getD 0 false = true}
    [true, false] ∈ A ∧ [false, true] ∉ A ∧
      ∃ d : ℕ, IsTwoApproximable (fun n => (n + 1) ^ d) A ∧
        IsIOLengthwiseTwoApproximable (fun n => (n + 1) ^ d) A := by
  intro A
  refine ⟨by simp [A], by simp [A], ?_⟩
  let f : List Bool × List Bool → Bool × Bool := fun p => (!(p.1.getD 0 false), false)
  have hf_poly : ComputableInPolyTime f (encPair encBits encBits) (encPair encBool encBool) :=
    ((bitsGetDWithInput (fst encBits encBits) (const 0) false).trans (of_finite Bool.not)).prod
      (const false)
  obtain ⟨T, S, hT, hS, hO⟩ := hf_poly.exists_computableInO
  obtain ⟨cT, dT, hT_le⟩ := hT.exists_le
  obtain ⟨C, ⟨kM, QM, _, tmM, htmM⟩, _⟩ := hO
  have hbound (p : List Bool × List Bool) :
      C * (T p + 1) ≤ C * (cT * 4 ^ dT + 1) * (max p.1.length p.2.length + 1) ^ dT + C := by
    have hlen : (encPair encBits encBits p).length + 1 ≤ 4 * (max p.1.length p.2.length + 1) := by
      simp only [length_encPair, encBits_apply]
      omega
    have h1 : T p ≤ cT * (4 * (max p.1.length p.2.length + 1)) ^ dT :=
      (hT_le p).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hlen dT))
    rw [mul_pow] at h1
    have h1_pow : 1 ≤ (max p.1.length p.2.length + 1) ^ dT := Nat.one_le_pow _ _ (by omega)
    calc C * (T p + 1)
        = C * T p + C := by ring
      _ ≤ C * (cT * (4 ^ dT * (max p.1.length p.2.length + 1) ^ dT)) + C :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C h1) C
      _ ≤ C * (cT * 4 ^ dT + 1) * (max p.1.length p.2.length + 1) ^ dT + C := by
          have hring : C * (cT * (4 ^ dT * (max p.1.length p.2.length + 1) ^ dT)) =
              C * (cT * 4 ^ dT) * (max p.1.length p.2.length + 1) ^ dT := by ring
          rw [hring]
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.le_succ _))) C
  have hts : ComputableInTimeAndSpace f (encPair encBits encBits) (encPair encBool encBool)
      (fun p => C * (cT * 4 ^ dT + 1) * (max p.1.length p.2.length + 1) ^ dT + C)
      (fun p => C * (S p + 1)) :=
    ⟨kM, QM, inferInstance, tmM, fun p => ⟨(htmM p).1, (htmM p).2.1.mono (hbound p), (htmM p).2.2⟩⟩
  obtain ⟨c_lin, hlin⟩ := hts.exists_space_linear
  have hts_fin : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      ComputableInTimeAndSpace f (encPair encBits encBits) (encPair encBool encBool)
        (fun p => c₁ * (max p.1.length p.2.length + 1) ^ dT + c₂)
        (fun p => s (max p.1.length p.2.length)) :=
    ⟨C * (cT * 4 ^ dT + 1), C,
      fun m => c_lin * (C * (cT * 4 ^ dT + 1) * (m + 1) ^ dT + C) + c_lin, hlin⟩
  have hneg : ∀ x y : List Bool,
      ¬ (((f (x, y)).1 = true ↔ x ∈ A) ∧ ((f (x, y)).2 = true ↔ y ∈ A)) := by
    intro x _ h
    have h1 := h.1
    dsimp only [f, A, Set.mem_ofPred_eq] at h1
    cases h0 : x.getD 0 false <;> simp at h1
  refine ⟨dT, ⟨f, hts_fin, hneg⟩, ⟨f, hts_fin, ?_⟩⟩
  exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun n x y _ _ => hneg x y)

/-- `andTupleLang zeroStar` is non-degenerate at block size `n = 2`. -/
theorem witness_andTupleLang :
    [false, false, false, false] ∈ andTupleLang zeroStar ∧
      [false, true, false, false] ∉ andTupleLang zeroStar := by
  constructor
  · refine ⟨2, rfl, fun i hi => ?_⟩
    interval_cases i <;> intro b hb <;>
      exact by simp only [List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false,
        or_self] at hb; exact hb
  · rintro ⟨n, hlen, hall⟩
    have h4 : 4 = n * n := hlen
    have hn : n = 2 := by nlinarith
    subst hn
    have h0 := hall 0 (by omega)
    have htrue := h0 true (by simp)
    cases htrue

/-- Non-vacuous witness for `IsCircuitSecureAt` on 2-bit parity (`n = 2, m = 1, s = 2`,
inhabited at `δ = 3 / 4, t = 1`). -/
theorem witness_isCircuitSecureAt :
    let f : BitString 2 → BitString 1 := fun x _ => xor (x 0) (x 1)
    f (fun _ => false) 0 = false ∧
      f (fun i => decide (i = 0)) 0 = true ∧
      (∃ δ : ℝ, ∃ t : ℕ, 0 < δ ∧ δ < 1 ∧ 1 ≤ t ∧ (t : ℝ) ≤ δ * 2) ∧
      IsCircuitSecureAt 2 1 2 f := by
  intro f
  refine ⟨rfl, rfl, ⟨3 / 4, 1, by norm_num, by norm_num, le_rfl, by norm_num⟩, ?_⟩
  intro δ hδ0 _ t ht1 ht_le C _
  have hδ_half : (1 / 2 : ℝ) ≤ δ := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have hcard : (#(univ.filter fun x : BitString 2 => C.eval interpretation x = f x) : ℝ) ≤
      (2 : ℝ) ^ 2 := by
    have h1 : #(univ.filter fun x : BitString 2 => C.eval interpretation x = f x) ≤ 2 ^ 2 := by
      calc _ ≤ #(univ : Finset (BitString 2)) := Finset.card_filter_le _ _
        _ = 2 ^ 2 := by simp
    exact_mod_cast h1
  have hprob : (#(univ.filter fun x : BitString 2 => C.eval interpretation x = f x) : ℝ) /
      (2 : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hcard
  have hrhs : (1 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 1 + δ := by norm_num; linarith
  exact hprob.trans hrhs

/-- `id` witnesses `IsSparselyManyOne (1 / 2) id n` for every `n : ℕ`. -/
theorem witness_isSparselyManyOne (n : ℕ) : IsSparselyManyOne (1 / 2) id n := by
  intro x hx
  have hcard : #(univ.filter fun y : BitString n => id (List.ofFn y) = id x) ≤ 1 := by
    refine Finset.card_le_one.2 fun y₁ hy₁ y₂ hy₂ => ?_
    have h1 : List.ofFn y₁ = x := (mem_filter.1 hy₁).2
    have h2 : List.ofFn y₂ = x := (mem_filter.1 hy₂).2
    funext i
    have hi1 : i.val < (List.ofFn y₁).length := by simp
    have hget := congrArg (fun l : List Bool => l.getD i.val false) (h1.trans h2.symm)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] using hget
  have hcard_r : (#(univ.filter fun y : BitString n => id (List.ofFn y) = id x) : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  have hexp : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    by_cases hn0 : n = 0
    · subst hn0; norm_num
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
  have hpow : (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) :=
    (one_le_div (by positivity)).2 hpow
  exact hcard_r.trans hone

/-- `zeroStar` belongs to `EEELog`. -/
theorem witness_EEELog : zeroStar ∈ EEELog := by
  refine ⟨fun _ => [false], fun p => p.2.all (! ·), ⟨1, fun _ => by simp⟩, ?_, fun x => ?_⟩
  · have hdec_poly :
        ComputableInPolyTime (fun p : List Bool × List Bool => p.2.all (! ·))
          (encPair encBits encBits) encBool := by
      have hzs_p : {p : List Bool × List Bool | p.2.all (! ·) = true} ∈
          P (encPair encBits encBits) := by
        have hred : PolyTimeReducible (encPair encBits encBits) encBits
            {p : List Bool × List Bool | p.2.all (! ·) = true} zeroStar :=
          ⟨fun p => p.2, snd encBits encBits, fun p => by simp [mem_zeroStar, List.all_eq_true]⟩
        exact hred.mem_P zeroStar_mem_P
      obtain ⟨dec, hdec, hiff⟩ := mem_P.1 hzs_p
      exact hdec.of_enc_eq fun p => congrArg encBool (Bool.eq_iff_iff.2 (hiff p))
    obtain ⟨T, S, hT, hS, hO⟩ := hdec_poly.exists_computableInO
    obtain ⟨cT, dT, hT_le⟩ := hT.exists_le
    obtain ⟨C, ⟨kM, QM, _, tmM, htmM⟩, _⟩ := hO
    have hts : ComputableInTimeAndSpace (fun p : List Bool × List Bool => p.2.all (! ·))
        (encPair encBits encBits) encBool
        (fun p => C * (cT * ((encPair encBits encBits p).length + 1) ^ dT + 1))
        (fun p => C * (S p + 1)) :=
      ⟨kM, QM, inferInstance, tmM, fun p =>
        ⟨(htmM p).1,
          (htmM p).2.1.mono (Nat.mul_le_mul_left C (Nat.add_le_add_right (hT_le p) 1)),
          (htmM p).2.2⟩⟩
    obtain ⟨c_lin, hlin⟩ := hts.exists_space_linear
    have hdt : {p : List Bool × List Bool | p.2.all (! ·) = true} ∈
        DTIME (encPair encBits encBits) (fun N => C * (cT * (N + 1) ^ dT + 1)) := by
      refine ⟨1, 0, fun N => c_lin * (C * (cT * (N + 1) ^ dT + 1)) + c_lin, ?_⟩
      obtain ⟨k2, Q2, _, tm2, htm2⟩ := hlin
      refine ⟨k2, Q2, inferInstance, tm2, fun p => ?_⟩
      have hind : indicator {q : List Bool × List Bool | q.2.all (! ·) = true} p =
          p.2.all (! ·) := by
        simp only [indicator, Set.mem_ofPred_eq]
        split_ifs with h
        · exact h.symm
        · exact (Bool.eq_false_iff.2 h).symm
      rw [hind]
      simpa only [one_mul, add_zero, Function.Embedding.coeFn_mk, encBool_apply] using htm2 p
    have hev : ∀ᶠ N : ℕ in atTop,
        C * (cT * (N + 1) ^ dT + 1) ≤ 2 ^ (2 ^ (2 ^ (4 * N))) := by
      let B := C * cT + C + 1
      refine eventually_atTop.2 ⟨Nat.log 2 (B + 2) + dT + 8, fun N hN => ?_⟩
      have h1 : C * (cT * (N + 1) ^ dT + 1) ≤ B * (N + 1) ^ dT := by
        have hpow1 : 1 ≤ (N + 1) ^ dT := Nat.one_le_pow _ _ (by omega)
        have hring : C * (cT * (N + 1) ^ dT + 1) = C * cT * (N + 1) ^ dT + C := by ring
        have hC : C ≤ C * (N + 1) ^ dT := Nat.le_mul_of_pos_right C hpow1
        have hring2 : C * cT * (N + 1) ^ dT + C * (N + 1) ^ dT = (C * cT + C) * (N + 1) ^ dT := by
          ring
        have hB : (C * cT + C) * (N + 1) ^ dT ≤ B * (N + 1) ^ dT :=
          Nat.mul_le_mul_right _ (by dsimp [B]; omega)
        omega
      have hp := poly_le_two_pow_lin B dT N
      have hlog : Nat.log 2 (B + 1) ≤ Nat.log 2 (B + 2) := Nat.log_mono_right (by omega)
      have hN_pow : N + 1 ≤ 2 ^ N := by have : N < 2 ^ N := Nat.lt_two_pow_self; omega
      have hlin2 : (Nat.log 2 (B + 1) + 1 + dT) * (N + 1) ≤ 2 ^ (2 * N) := by
        calc _ ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hN_pow hN_pow
          _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
      have h2 : 2 * N ≤ 2 ^ (4 * N) :=
        (by omega : 2 * N ≤ 4 * N).trans Nat.lt_two_pow_self.le
      exact h1.trans (hp.trans (Nat.pow_le_pow_right (by norm_num)
        (hlin2.trans (Nat.pow_le_pow_right (by norm_num) h2))))
    exact ⟨4, DTIME_mono_of_eventually_le hev hdt⟩
  · simp [mem_zeroStar, List.all_eq_true]

/-- Non-degenerate witnesses for `tallySet`, `tallyBlock`, and `tallyEncode`. -/
theorem witness_tallyBlock_and_tallyEncode :
    List.replicate (towerTwo 2) false ∈ tallySet ∧
      List.replicate (towerTwo 2) false ∈ tallyBlock 1 ∧
      List.replicate (towerTwo (rankOfBits [false, false])) false ∈ tallyEncode zeroStar ∧
      List.replicate (towerTwo (rankOfBits [true, false])) false ∉ tallyEncode zeroStar := by
  refine ⟨⟨2, rfl⟩, ⟨2, by norm_num, by norm_num, rfl⟩,
    ⟨[false, false], witness_zeroStar_nondegenerate.1, rfl⟩, ?_⟩
  rintro ⟨x, hx, heq⟩
  have hlen := towerTwo_injective (by simpa using congrArg List.length heq)
  have hxeq := rankOfBits_bijective.1 hlen
  subst hxeq
  exact witness_zeroStar_nondegenerate.2 hx

/-- Non-degenerate witnesses for `owpHardLang` and `bmTag` on the identity permutation. -/
theorem witness_owpHardLang_and_bmTag :
    [true, true, false, false] ∈ owpHardLang id ∧
      [false, false, false, false] ∉ owpHardLang id ∧
      (bmTag id (true, false) [true, false, true, false]).length = 6 := by
  have hinv : ∀ w : List Bool, Function.invFun (id : List Bool → List Bool) w = w := fun w =>
    Function.leftInverse_invFun Function.injective_id w
  refine ⟨?_, ?_, length_bmTag (fun _ => rfl) _ _⟩
  · refine ⟨by norm_num, ?_⟩
    simp [hinv]
  · rintro ⟨_, h⟩
    simp [hinv] at h

/-- Non-degenerate membership and non-membership witnesses for `hyp2Join`, `hyp2MajLang`, and
`majThreeLang` on `zeroStar`. -/
theorem witness_hyp2_and_majThree :
    [false, false, false] ∈ hyp2Join zeroStar ∧
      [false, true, false] ∉ hyp2Join zeroStar ∧
      encList encBits [[false, false, false, false], [false, false],
        [false, false, false, false]] ∈ hyp2MajLang zeroStar ∧
      [false] ∉ hyp2MajLang zeroStar ∧
      encList encBits [[false, false, false, false], [false, false],
        [false, false, false, false]] ∈ majThreeLang 2 zeroStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mem_hyp2Join_false.2 witness_zeroStar_nondegenerate.1
  · exact mt mem_hyp2Join_false.1 witness_zeroStar_nondegenerate.2
  · refine ⟨[false, false, false, false], [false, false], [false, false, false, false],
      rfl, rfl, rfl, Or.inr (Or.inl ⟨witness_andTupleLang.1, witness_andTupleLang.1⟩)⟩
  · rintro ⟨x, y, z, heq, _, _, _⟩
    have hlen := congrArg List.length heq
    simp [encBits_apply] at hlen
    omega
  · refine ⟨[false, false, false, false], [false, false], [false, false, false, false],
      rfl, rfl, ?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · have hrt : rootD 2 4 = 2 := by
        have h := rootD_pow (d := 2) (by norm_num) 2
        simpa using h
      simpa using hrt.symm
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb; exact hb
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb; exact hb

end Papers.arxiv_1001_0117
