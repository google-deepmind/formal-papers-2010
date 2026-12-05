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

public import Papers.arxiv_1001_4987.APReduction
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.ApproximateCounting
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FunProp

/-!
# Stockmeyer AP-reductions from `#SAT` via threshold-gap reductions

Using Stockmeyer's approximate counting estimator (`Cslib.Complexity.Stockmeyer`) and the
Cook–Levin `NP`-hardness of `SAT`, this file proves that any counting problem `(encB, g)` admitting
a polynomial-time threshold-gap reduction from `SAT` — mapping satisfiable formulas to instances
with `g (red φ) > 2 * thresh φ` and unsatisfiable formulas to instances with
`2 * g (red φ) ≤ thresh φ` — satisfies `SharpSAT ≤_AP g`.

## Main results

* `Papers.arxiv_1001_4987.APReducible.of_SAT_threshold_gap`: `SharpSAT ≤_AP g` from a
  polynomial-time threshold-gap reduction from `SAT`.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Probability
open Turing.MultiTapeTM

/-! ### Auxiliary NP relation for `(φ, p)` counting `SharpSAT φ` -/

/-- NP relation on `(φ, p) : CNF ℕ × ℕ` whose witness set has exact cardinality `SharpSAT φ`,
while its encoded instance length `N = |(φ, p)|` is at least `p`. -/
private noncomputable def sharpSATPairRel : NPRelation (encPair encCNF encUnary) where
  certLength := Polynomial.X
  verifier := fun p => SharpSAT.verifier (p.1.1, p.2)
  computableInPolyTime_verifier :=
    SharpSAT.computableInPolyTime_verifier.comp
      (((ComputableInPolyTime.fst encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encBits)).prod
        (ComputableInPolyTime.snd (encPair encCNF encUnary) encBits))

private theorem getD_mem_of_isFirst {φ : CNF ℕ} {i : ℕ} (h : SharpSAT.isFirst φ i = true) :
    φ.vars.getD i 0 ∈ φ.vars ∧ φ.vars.idxOf (φ.vars.getD i 0) = i := by
  simp only [SharpSAT.isFirst, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by rw [List.getD_eq_getElem _ _ h.1]; exact List.getElem_mem h.1, h.2⟩

private theorem card_witnessSet_sharpSATPairRel (φ : CNF ℕ) (p : ℕ) :
    (sharpSATPairRel.witnessSet (φ, p)).card = SharpSAT φ := by
  set N := (encPair encCNF encUnary (φ, p)).length
  have hlen : (encCNF φ).length ≤ N := by
    simp only [N, length_encPair]; omega
  have hlt : ∀ {v : ℕ}, v ∈ φ.vars → φ.vars.idxOf v < N := fun hv =>
    ((List.idxOf_lt_length_iff.2 hv).trans_le (SAT.length_vars_le φ)).trans_le hlen
  have hcast :
      (sharpSATPairRel.witnessSet (φ, p)).card =
        (Finset.univ.filter fun w : Fin N → Bool =>
          SharpSAT.verifier (φ, List.ofFn w) = true).card := by
    let e : BitString (sharpSATPairRel.certLength.eval N) ≃ (Fin N → Bool) :=
      Equiv.arrowCongr (finCongr (by simp [sharpSATPairRel])) (Equiv.refl Bool)
    have hof : ∀ w : BitString (sharpSATPairRel.certLength.eval N),
        List.ofFn w = List.ofFn (e w) := fun w => by
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; simp [sharpSATPairRel])
        fun i hi1 hi2 => ?_
      simp [e]
    refine Finset.card_bij (fun w _ => e w) (fun w hw => ?_)
      (fun _ _ _ _ h => e.injective h) (fun w hw => ?_)
    · rw [NPRelation.witnessSet, Finset.mem_filter] at hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hof w]
      exact hw.2
    · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [Finset.mem_filter] at hw
      rw [NPRelation.witnessSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change SharpSAT.verifier (φ, List.ofFn (e.symm w)) = true
      rw [hof, e.apply_symm_apply]
      exact hw.2
  rw [hcast, SharpSAT]
  symm
  have hgetD_idxOf : ∀ {v : ℕ}, v ∈ φ.vars → φ.vars.getD (φ.vars.idxOf v) 0 = v := by
    intro v hv
    have hi : φ.vars.idxOf v < φ.vars.length := List.idxOf_lt_length_iff.mpr hv
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
  have hgetD_ofFn : ∀ (w : Fin N → Bool) (k : ℕ) (hk : k < N),
      (List.ofFn w).getD k false = w ⟨k, hk⟩ := by
    intro w k hk
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
  refine CNF.modelCount_eq_card_filter
    (fun σ (i : Fin N) => SharpSAT.isFirst φ i && σ (φ.vars.getD i 0))
    (fun w => SharpSAT.verifier (φ, List.ofFn w) = true)
    (fun σ τ _ _ => ⟨fun h v hv => ?_, fun h => funext fun i => ?_⟩) fun w => ⟨fun hw => ?_, ?_⟩
  · simpa only [SharpSAT.isFirst_idxOf hv, hgetD_idxOf hv, Bool.true_and] using
      congrFun h ⟨_, hlt hv⟩
  · cases hi : SharpSAT.isFirst φ i
    · rfl
    · simp only [Bool.true_and]
      exact h _ (getD_mem_of_isFirst hi).1
  · simp only [SharpSAT.verifier, Bool.and_eq_true] at hw
    refine ⟨SAT.assignment φ (List.ofFn w), hw.1, funext fun i => ?_⟩
    cases hi : SharpSAT.isFirst φ i
    · rw [Bool.false_and]
      cases hwi : w i
      · rfl
      · exact absurd (hi ▸ SharpSAT.canonical_eq_true_iff.1 hw.2 i (by simp)
          (by rw [hgetD_ofFn w i.val i.2, hwi])) Bool.false_ne_true
    · rw [Bool.true_and, SAT.assignment, (getD_mem_of_isFirst hi).2, hgetD_ofFn w i.val i.2]
  · rintro ⟨σ, hσ, rfl⟩
    simp only [SharpSAT.verifier, Bool.and_eq_true]
    refine ⟨(CNF.eval_congr fun v hv => ?_).trans hσ,
      SharpSAT.canonical_eq_true_iff.2 fun i hi h => ?_⟩
    · rw [SAT.assignment, hgetD_ofFn _ _ (hlt hv)]
      simp only [SharpSAT.isFirst_idxOf hv, hgetD_idxOf hv, Bool.true_and]
    · rw [List.length_ofFn] at hi
      rw [hgetD_ofFn _ _ hi, Bool.and_eq_true] at h
      exact h.1

/-! ### Polynomial-time Stockmeyer primitives on `sharpSATPairRel` -/

private noncomputable def qStock : Polynomial ℕ := Polynomial.X + 1

private theorem unary_of_eval {f : ℕ → ℕ} (P : Polynomial ℕ) (h : ∀ n, P.eval n = f n) :
    ComputableInPolyTime f encUnary encUnary := by
  rw [show f = P.eval from funext fun n => (h n).symm]
  exact ComputableInPolyTime.unary_eval P

private noncomputable abbrev stockCopies (n : ℕ) : ℕ := Stockmeyer.copies qStock n
private noncomputable abbrev stockTupleLen (n : ℕ) : ℕ :=
  Stockmeyer.tupleLength sharpSATPairRel qStock n
private noncomputable abbrev stockMajority (n : ℕ) : ℕ :=
  Stockmeyer.majority sharpSATPairRel qStock n
private noncomputable abbrev stockTrials (n : ℕ) : ℕ :=
  Stockmeyer.trials sharpSATPairRel qStock n
private noncomputable abbrev stockSeedLen (n : ℕ) : ℕ :=
  Stockmeyer.seedLength sharpSATPairRel qStock n
private noncomputable def stockRandLen (n : ℕ) : ℕ :=
  Stockmeyer.randomLength sharpSATPairRel qStock n
private def stockQCount (n : ℕ) : ℕ :=
  (7 * (n + 1) * n + 1) * (2 * (6 * (7 * (n + 1) * n + 1 + (n + 2))))

private theorem stockQCount_eq (n : ℕ) :
    stockQCount n = (stockTupleLen n + 1) * stockTrials n := by
  simp [stockQCount, stockTupleLen, stockTrials, Stockmeyer.tupleLength, Stockmeyer.trials,
    Stockmeyer.majority, Stockmeyer.copies, qStock, sharpSATPairRel]

private theorem unary_stockCopies : ComputableInPolyTime stockCopies encUnary encUnary :=
  unary_of_eval (Polynomial.C 7 * qStock) fun n => by simp [stockCopies, Stockmeyer.copies]

private theorem unary_stockTupleLen : ComputableInPolyTime stockTupleLen encUnary encUnary :=
  unary_of_eval (Polynomial.C 7 * qStock * sharpSATPairRel.certLength) fun n => by
    simp [stockTupleLen, Stockmeyer.tupleLength]

private theorem unary_stockMajority : ComputableInPolyTime stockMajority encUnary encUnary :=
  unary_of_eval
    (Polynomial.C 6 * (Polynomial.C 7 * qStock * sharpSATPairRel.certLength + 1 +
      (Polynomial.X + 2))) fun n => by
    simp [stockMajority, Stockmeyer.majority]

private theorem unary_stockTrials : ComputableInPolyTime stockTrials encUnary encUnary :=
  unary_of_eval
    (Polynomial.C 2 * (Polynomial.C 6 *
      (Polynomial.C 7 * qStock * sharpSATPairRel.certLength + 1 + (Polynomial.X + 2)))) fun n => by
    simp [stockTrials, Stockmeyer.trials]

private theorem unary_stockSeedLen : ComputableInPolyTime stockSeedLen encUnary encUnary :=
  unary_of_eval
    ((Polynomial.C 7 * qStock * sharpSATPairRel.certLength) *
      (Polynomial.C 7 * qStock * sharpSATPairRel.certLength) +
      Polynomial.C 7 * qStock * sharpSATPairRel.certLength) fun n => by
    simp [stockSeedLen, Stockmeyer.seedLength]

private theorem unary_stockRandLen : ComputableInPolyTime stockRandLen encUnary encUnary :=
  unary_of_eval
    (let M := Polynomial.C 7 * qStock * sharpSATPairRel.certLength
     (M + 1) * (Polynomial.C 2 * (Polynomial.C 6 * (M + 1 + (Polynomial.X + 2)))) * (M * M + M))
    fun n => by simp [stockRandLen, Stockmeyer.randomLength]

private theorem unary_stockQCount : ComputableInPolyTime stockQCount encUnary encUnary :=
  unary_of_eval
    (let M := Polynomial.C 7 * qStock * sharpSATPairRel.certLength
     (M + 1) * (Polynomial.C 2 * (Polynomial.C 6 * (M + 1 + (Polynomial.X + 2)))))
    fun n => by rw [stockQCount_eq]; simp [stockTupleLen, stockTrials]

private theorem computableInPolyTime_stockQuery :
    ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ =>
        Stockmeyer.query sharpSATPairRel qStock p.1 p.2)
      (encPair (encPair (encPair encCNF encUnary) encBits) encUnary)
      (encHashQuery (CNF ℕ × ℕ) (encPair encCNF encUnary)) := by
  let encX := encPair encCNF encUnary
  let encXR := encPair encX encBits
  have hn : ComputableInPolyTime (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ => (encX p.1.1).length)
      (encPair encXR encUnary) encUnary := by fun_prop
  have hk := unary_stockCopies.comp hn
  have htr := unary_stockTrials.comp hn
  have hK := unary_stockSeedLen.comp hn
  have hlevel : ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ => p.2 / stockTrials (encX p.1.1).length)
      (encPair encXR encUnary) encUnary :=
    ComputableInPolyTime.unary_div' (ComputableInPolyTime.snd encXR encUnary) htr
  have hseed : ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ =>
        Cslib.BitString.listRow (stockSeedLen (encX p.1.1).length) p.2 p.1.2)
      (encPair encXR encUnary) encBits :=
    ComputableInPolyTime.bitsRowWithInput hK (ComputableInPolyTime.snd encXR encUnary)
      ((ComputableInPolyTime.snd encX encBits).comp (ComputableInPolyTime.fst encXR encUnary))
  have hinst : ComputableInPolyTime (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ => p.1.1)
      (encPair encXR encUnary) encX :=
    (ComputableInPolyTime.fst encX encBits).comp (ComputableInPolyTime.fst encXR encUnary)
  exact encHashQuery_mk_polyTime (CNF ℕ × ℕ) encX hinst hk hlevel hseed

private theorem computableInPolyTime_stockEstimateOf :
    ComputableInPolyTime
      (fun x : (CNF ℕ × ℕ) × List Bool =>
        Stockmeyer.estimateOf sharpSATPairRel qStock x.1 x.2)
      (encPair (encPair encCNF encUnary) encBits) encNat := by
  let encX := encPair encCNF encUnary
  let encXA := encPair encX encBits
  have hn : ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × List Bool => (encX x.1).length)
      encXA encUnary := by fun_prop
  have hyes : ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ =>
        Stockmeyer.levelYes sharpSATPairRel qStock p.1.1 p.1.2 p.2)
      (encPair encXA encUnary) encBool := by
    have hn' := hn.comp (ComputableInPolyTime.fst encXA encUnary)
    have hrow : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × List Bool) × ℕ =>
          Cslib.BitString.listRow (stockTrials (encX p.1.1).length) p.2 p.1.2)
        (encPair encXA encUnary) encBits :=
      ComputableInPolyTime.bitsRowWithInput (unary_stockTrials.comp hn')
        (ComputableInPolyTime.snd encXA encUnary)
        ((ComputableInPolyTime.snd encX encBits).comp (ComputableInPolyTime.fst encXA encUnary))
    have hlt := ComputableInPolyTime.unary_lt' (unary_stockMajority.comp hn')
      (ComputableInPolyTime.bitsCountWithInput hrow (.const true))
    refine hlt.of_enc_eq fun p => ?_
    unfold Stockmeyer.levelYes
    rfl
  have hM := unary_stockTupleLen.comp hn
  have hk := unary_stockCopies.comp hn
  have hfind := ComputableInPolyTime.findGreatest
    (predicate := fun b j => Stockmeyer.levelYes sharpSATPairRel qStock b.1 b.2 j = true)
    hM (hyes.of_enc_eq fun _ => by simp only [Bool.decide_eq_true])
  have hzero : ComputableInPolyTime
      (fun b : (CNF ℕ × ℕ) × List Bool =>
        Stockmeyer.levelYes sharpSATPairRel qStock b.1 b.2 0) encXA encBool :=
    hyes.comp (ComputableInPolyTime.id'.prod (.const 0))
  have hest : ComputableInPolyTime
      (fun b : (CNF ℕ × ℕ) × List Bool =>
        Probability.ApproximateCounting.estimate (stockTupleLen (encX b.1).length)
          fun j => Stockmeyer.levelYes sharpSATPairRel qStock b.1 b.2 j = true) encXA encNat := by
    unfold Probability.ApproximateCounting.estimate
    exact hzero.ite' (ComputableInPolyTime.binary_pow' (.const 2) hfind) (.const 0)
  exact ComputableInPolyTime.binary_nthRoot' hk
    (ComputableInPolyTime.binary_mul' (.const 16) hest)

/-! ### Truncated-reply threshold voting -/

/-- Decide `thresh < Y` from `List.take ((encNat thresh).length + 1) (encNat Y)` without needing
any upper bound on `Y`. -/
private def voteReply (thresh : ℕ) (w : List Bool) : Bool :=
  decide ((encNat thresh).length + 1 ≤ w.length) || decide (thresh < ofBits w)

private theorem voteReply_take_encNat (thresh Y : ℕ) :
    voteReply thresh (List.take ((encNat thresh).length + 1) (encNat Y)) = decide (thresh < Y) := by
  unfold voteReply
  by_cases hlt : thresh < Y
  · simp only [hlt, decide_true, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hlen : (encNat thresh).length + 1 ≤ (encNat Y).length
    · left; rw [List.length_take, Nat.min_eq_left hlen]
    · right
      have htake : List.take ((encNat thresh).length + 1) (encNat Y) = encNat Y :=
        List.take_of_length_le (by omega)
      rw [htake, ofBits_encNat]
      exact hlt
  · simp only [hlt, decide_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt]
    have hle : Y ≤ thresh := Nat.le_of_not_lt hlt
    have hsz : (encNat Y).length ≤ (encNat thresh).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      exact Nat.size_le_size hle
    have htake : List.take ((encNat thresh).length + 1) (encNat Y) = encNat Y :=
      List.take_of_length_le (by omega)
    rw [htake, ofBits_encNat]
    exact ⟨by omega, hle⟩

private theorem threshold_of_approxExp_two {g thresh Y : ℕ} (happrox : ApproxExp g 2 Y) :
    (2 * thresh < g → thresh < Y) ∧ (2 * g ≤ thresh → Y ≤ thresh) := by
  have hexp_lt2 : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h1]
      exact Real.exp_one_lt_three.trans (by norm_num)
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hexp_gt_half : (1 : ℝ) / 2 < Real.exp (-((1 : ℝ) / 2)) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
    simpa only [one_div] using hexp_lt2
  obtain ⟨hlo, hhi⟩ := happrox
  simp only [Nat.cast_ofNat] at hlo hhi
  constructor
  · intro hgt
    by_cases ht0 : thresh = 0
    · subst ht0
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hgt
      have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le (by positivity) hlo
      exact_mod_cast hYpos
    · have hgtR : (2 * thresh : ℝ) < g := by exact_mod_cast hgt
      have hYgt : (thresh : ℝ) < Y := by nlinarith
      exact_mod_cast hYgt
  · intro hle
    by_cases hg0 : g = 0
    · subst hg0
      have hY0 : Y = 0 := ApproxExp.eq_zero_of_zero ⟨hlo, hhi⟩
      omega
    · have hgpos : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
      have hleR : (2 * g : ℝ) ≤ thresh := by exact_mod_cast hle
      have hYlt : (Y : ℝ) < thresh := by nlinarith
      exact Nat.le_of_lt (by exact_mod_cast hYlt)

/-! ### Exact PMF of counting-loop oracle iterations -/

private theorem evalWordOracle_iterate_count (O : List Bool → PMF (List Bool))
    (step : WordOracleComp Unit Bool) :
    ∀ (n c : ℕ),
      evalWordOracle O
        (OracleComp.iterate n (fun acc => (fun b => if b then acc + 1 else acc) <$> step) c) =
      (Probability.PMF.iid (evalWordOracle O step) n).map
        (fun v => c + (Finset.univ.filter fun i : Fin n => v i = true).card) := by
  intro n
  induction n with
  | zero =>
    intro c
    simp [OracleComp.iterate, evalWordOracle_pure, Probability.PMF.iid]
  | succ n ih =>
    intro c
    rw [OracleComp.iterate_succ_bind]
    have hbind : evalWordOracle O
        (((fun b => if b then c + 1 else c) <$> step) >>= fun acc =>
          OracleComp.iterate n (fun acc => (fun b => if b then acc + 1 else acc) <$> step) acc) =
        (evalWordOracle O step).bind fun b =>
          evalWordOracle O (OracleComp.iterate n
            (fun acc => (fun b => if b then acc + 1 else acc) <$> step)
            (if b then c + 1 else c)) := by
      rw [evalWordOracle_bind, evalWordOracle_map, PMF.bind_map]
      rfl
    rw [hbind]
    simp_rw [ih]
    rw [Probability.PMF.iid]
    change _ = PMF.map _ (PMF.bind (evalWordOracle O step) fun a =>
      PMF.map (Fin.cons (α := fun _ => Bool) a)
        (Probability.PMF.iid (evalWordOracle O step) n))
    rw [PMF.map_bind]
    congr 1; funext b
    rw [PMF.map_comp]
    congr 1; funext v
    simp only [Function.comp_def, Fin.card_filter_univ_succ, Fin.cons_zero, Fin.cons_succ]
    cases b
    · simp
    · simp; omega

private theorem length_encHashQuery_stockQuery_le (xp : CNF ℕ × ℕ) (r : List Bool) (idx : ℕ)
    (hidx : idx ≤ stockQCount (encPair encCNF encUnary xp).length) :
    (encHashQuery (CNF ℕ × ℕ) (encPair encCNF encUnary)
      (Stockmeyer.query sharpSATPairRel qStock (xp, r) idx)).length ≤
      10000 * ((encPair encCNF encUnary xp).length + 1) ^ 6 := by
  let encX := encPair encCNF encUnary
  set N := (encX xp).length
  have hM : stockTupleLen N = 7 * (N + 1) * N := by
    simp [stockTupleLen, Stockmeyer.tupleLength, Stockmeyer.copies, qStock, sharpSATPairRel]
  have htr_pos : 0 < stockTrials N := by
    simp only [stockTrials, Stockmeyer.trials, Stockmeyer.majority]; omega
  have hlev : idx / stockTrials N ≤ stockTupleLen N + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred htr_pos]
    calc idx ≤ (stockTupleLen N + 1) * stockTrials N := by rwa [← stockQCount_eq]
      _ = stockTrials N * (stockTupleLen N + 1) := mul_comm _ _
      _ ≤ stockTrials N * (stockTupleLen N + 1) + (stockTrials N - 1) := Nat.le_add_right _ _
  have hseed : (Cslib.BitString.listRow (stockSeedLen N) idx r).length = stockSeedLen N := by
    simp [Cslib.BitString.listRow, List.length_take, List.length_replicate]
  have hq_len :
      (encHashQuery (CNF ℕ × ℕ) encX (Stockmeyer.query sharpSATPairRel qStock (xp, r) idx)).length ≤
        8 * N + 8 * stockCopies N + 4 * (idx / stockTrials N) + 2 * stockSeedLen N + 20 := by
    have hpair_len : ∀ {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (p : α × β),
        (encPair e1 e2 p).length = 2 * (e1 p.1).length + 1 + (e2 p.2).length :=
      fun e1 e2 p => length_encPair (enc₁ := e1) (enc₂ := e2) p
    rw [encHashQuery_apply, encHashQueryFields, hpair_len encX, hpair_len encUnary,
      hpair_len encUnary]
    dsimp only [Stockmeyer.query]
    change 2 * N + 1 + (2 * (encUnary (stockCopies N)).length + 1 +
      (2 * (encUnary (idx / stockTrials N)).length + 1 +
        (encBits (Cslib.BitString.listRow (stockSeedLen N) idx r)).length)) ≤ _
    rw [encUnary_apply, encUnary_apply, encBits_apply, List.length_replicate, List.length_replicate,
      hseed]
    omega
  have h1 : N ≤ (N + 1) ^ 6 := le_trans (Nat.le_succ N) (Nat.le_self_pow (by norm_num) (N + 1))
  have h2 : stockCopies N ≤ 7 * (N + 1) := by
    simp [stockCopies, Stockmeyer.copies, qStock]
  have h3 : stockTupleLen N ≤ 7 * (N + 1) ^ 2 := by
    rw [hM]; nlinarith
  have h4 : stockSeedLen N ≤ 56 * (N + 1) ^ 4 := by
    simp only [stockSeedLen, Stockmeyer.seedLength]
    nlinarith
  have hp1 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) (N + 1)
  have hp2 : (N + 1) ^ 2 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num)
  have hp4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num)
  have hp0 : 1 ≤ (N + 1) ^ 6 := Nat.one_le_pow 6 (N + 1) (Nat.succ_pos N)
  nlinarith

private theorem poly_comp3_bound (cH dH cG dG cR dR N : ℕ) :
    2 * (cR * (cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1) ^ dR) + 10 ≤
      (2 * cR * ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR + 20) * (N + 1) ^ (dH * dG * dR + 1) := by
  have h1 : cH * (N + 1) ^ dH + 1 ≤ (cH + 1) * (N + 1) ^ dH := by
    have := Nat.one_le_pow dH (N + 1) (Nat.succ_pos N)
    nlinarith
  have h2 : cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1 ≤
      ((cG + 1) * (cH + 1) ^ dG + 1) * (N + 1) ^ (dH * dG) := by
    have hp : ((cH + 1) * (N + 1) ^ dH) ^ dG = (cH + 1) ^ dG * (N + 1) ^ (dH * dG) := by
      rw [mul_pow, ← pow_mul]
    have hpow1 : (cH * (N + 1) ^ dH + 1) ^ dG ≤ (cH + 1) ^ dG * (N + 1) ^ (dH * dG) := by
      rw [← hp]; exact Nat.pow_le_pow_left h1 dG
    have hone : 1 ≤ (N + 1) ^ (dH * dG) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hmul := Nat.mul_le_mul_left cG hpow1
    have hadd : cG * ((cH + 1) ^ dG * (N + 1) ^ (dH * dG)) + 1 ≤
        ((cG + 1) * (cH + 1) ^ dG + 1) * (N + 1) ^ (dH * dG) := by
      have : cG * ((cH + 1) ^ dG * (N + 1) ^ (dH * dG)) ≤
          ((cG + 1) * (cH + 1) ^ dG) * (N + 1) ^ (dH * dG) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ cG))
      rw [add_mul, one_mul]
      exact Nat.add_le_add this hone
    exact (Nat.add_le_add_right hmul 1).trans hadd
  have h3 : cR * (cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1) ^ dR ≤
      cR * ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR * (N + 1) ^ (dH * dG * dR) := by
    have hp : (((cG + 1) * (cH + 1) ^ dG + 1) * (N + 1) ^ (dH * dG)) ^ dR =
        ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR * (N + 1) ^ (dH * dG * dR) := by
      rw [mul_pow, ← pow_mul]
    calc cR * (cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1) ^ dR
        ≤ cR * ((((cG + 1) * (cH + 1) ^ dG + 1) * (N + 1) ^ (dH * dG)) ^ dR) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 dR)
      _ = cR * ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR * (N + 1) ^ (dH * dG * dR) := by
          rw [hp, ← mul_assoc]
  have hD1 : (N + 1) ^ (dH * dG * dR) ≤ (N + 1) ^ (dH * dG * dR + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.le_succ _)
  have hD0 : 1 ≤ (N + 1) ^ (dH * dG * dR + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have h4 : cR * (cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1) ^ dR ≤
      cR * ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR * (N + 1) ^ (dH * dG * dR + 1) :=
    h3.trans (Nat.mul_le_mul_left _ hD1)
  have h5 : 2 * (cR * (cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1) ^ dR) ≤
      2 * cR * ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR * (N + 1) ^ (dH * dG * dR + 1) := by
    have := Nat.mul_le_mul_left 2 h4
    simpa only [mul_assoc] using this
  have h6 : 10 ≤ 20 * (N + 1) ^ (dH * dG * dR + 1) := by nlinarith
  rw [add_mul]
  exact Nat.add_le_add h5 h6

/-! ### Stockmeyer oracle machine and PPT certificate -/

private noncomputable def stockQueryFormula (gSAT : HashQuery (CNF ℕ × ℕ) → CNF ℕ)
    (st : ((CNF ℕ × ℕ) × List Bool) × List Bool) : CNF ℕ :=
  let N := (encPair encCNF encUnary st.1.1).length
  let Q := stockQCount N
  let idx := if st.2.length < Q then st.2.length else 0
  gSAT (Stockmeyer.query sharpSATPairRel qStock st.1 idx)

private def stockVoteStep {β : Type} (encB : β ↪ List Bool) (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (ψ : CNF ℕ) (acc : ℕ) : WordOracleComp Unit ℕ :=
  (fun w => if voteReply (thresh ψ) w then acc + 1 else acc) <$>
    (List.take ((encNat (thresh ψ)).length + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encPair encB encUnary (red ψ, 2)))

private def stockAmpQuery {β : Type} (encB : β ↪ List Bool) (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (pK : CNF ℕ × ℕ) : WordOracleComp Unit Bool :=
  (fun cnt => decide (pK.2 < cnt)) <$>
    OracleComp.iterate (2 * pK.2) (stockVoteStep encB red thresh pK.1) 0

private def stockQueryStep
    (amp : CNF ℕ × ℕ → WordOracleComp Unit Bool)
    (qf : ((CNF ℕ × ℕ) × List Bool) × List Bool → CNF ℕ)
    (xr : (CNF ℕ × ℕ) × List Bool) (ans : List Bool) : WordOracleComp Unit (List Bool) :=
  let Q := stockQCount (encPair encCNF encUnary xr.1).length
  (· :: ans) <$> amp (qf (xr, ans), 4 * (Q + 4))

private def stockRunQueries
    (amp : CNF ℕ × ℕ → WordOracleComp Unit Bool)
    (qf : ((CNF ℕ × ℕ) × List Bool) × List Bool → CNF ℕ)
    (xr : (CNF ℕ × ℕ) × List Bool) : WordOracleComp Unit (List Bool) :=
  OracleComp.iterate (stockQCount (encPair encCNF encUnary xr.1).length)
    (stockQueryStep amp qf xr) []

private noncomputable def stockMachine {β : Type} (encB : β ↪ List Bool)
    (gSAT : HashQuery (CNF ℕ × ℕ) → CNF ℕ) (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (xp : CNF ℕ × ℕ) : WordOracleComp Unit ℕ := do
  let r ← ProbOracleComp.sample
    (BitString.sampleList (stockRandLen (encPair encCNF encUnary xp).length))
  let ans_rev ← stockRunQueries (stockAmpQuery encB red thresh) (stockQueryFormula gSAT) (xp, r)
  pure (Stockmeyer.estimateOf sharpSATPairRel qStock xp ans_rev.reverse)

private theorem stockQueryFormula_poly (gSAT : HashQuery (CNF ℕ × ℕ) → CNF ℕ)
    (hgSAT_poly : ComputableInPolyTime gSAT
      (encHashQuery (CNF ℕ × ℕ) (encPair encCNF encUnary)) encCNF) :
    ComputableInPolyTime (stockQueryFormula gSAT)
      (encPair (encPair (encPair encCNF encUnary) encBits) encBits) encCNF := by
  let encX := encPair encCNF encUnary
  let encXR := encPair encX encBits
  have hN : ComputableInPolyTime
      (fun st : ((CNF ℕ × ℕ) × List Bool) × List Bool => (encX st.1.1).length)
      (encPair encXR encBits) encUnary := by fun_prop
  have hQ := unary_stockQCount.comp hN
  have hlen : ComputableInPolyTime
      (fun st : ((CNF ℕ × ℕ) × List Bool) × List Bool => st.2.length)
      (encPair encXR encBits) encUnary := by fun_prop
  have hcond := ComputableInPolyTime.unary_lt' hlen hQ
  have hidx : ComputableInPolyTime
      (fun st : ((CNF ℕ × ℕ) × List Bool) × List Bool =>
        if st.2.length < stockQCount (encX st.1.1).length then st.2.length else 0)
      (encPair encXR encBits) encUnary :=
    (hcond.ite' hlen (.const 0)).of_enc_eq fun st => by simp
  have hq := computableInPolyTime_stockQuery.comp
    ((ComputableInPolyTime.fst encXR encBits).prod hidx)
  exact hgSAT_poly.comp hq

private theorem stockVoteStep_ppt {β : Type} {encB : β ↪ List Bool}
    (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (hred_poly : ComputableInPolyTime red encCNF encB)
    (hthresh_poly : ComputableInPolyTime thresh encCNF encNat) :
    IsOraclePPTOn (encPair encCNF encUnary) encUnary
      (fun pair => stockVoteStep encB red thresh pair.1 pair.2) := by
  have hψ : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1) (encPair encCNF encUnary) encCNF :=
    ComputableInPolyTime.fst _ _
  have hacc : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hreq : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => encPair encB encUnary (red p.1, 2))
      (encPair encCNF encUnary) encBits :=
    ((hred_poly.comp hψ).prod (.const 2)).encoding_comp
  have hlim : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => (encNat (thresh p.1)).length + 1)
      (encPair encCNF encUnary) encUnary := by
    have hth := hthresh_poly.comp hψ
    have htl : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (encNat (thresh p.1)).length)
        (encPair encCNF encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add' htl (.const 1)
  have hq := IsOraclePPTOn.query_take () hreq hlim
  have hpost : ComputableInPolyTime
      (fun z : (CNF ℕ × ℕ) × List Bool =>
        if voteReply (thresh z.1.1) z.2 then z.1.2 + 1 else z.1.2)
      (encPair (encPair encCNF encUnary) encBits) encUnary := by
    have hth := hthresh_poly.comp
      (hψ.comp (ComputableInPolyTime.fst (encPair encCNF encUnary) encBits))
    have htl : ComputableInPolyTime
        (fun z : (CNF ℕ × ℕ) × List Bool => (encNat (thresh z.1.1)).length + 1)
        (encPair (encPair encCNF encUnary) encBits) encUnary :=
      hlim.comp (ComputableInPolyTime.fst (encPair encCNF encUnary) encBits)
    have hwlen : ComputableInPolyTime
        (fun z : (CNF ℕ × ℕ) × List Bool => z.2.length)
        (encPair (encPair encCNF encUnary) encBits) encUnary := by fun_prop
    have hcond1 := ComputableInPolyTime.unary_le' htl hwlen
    have hof : ComputableInPolyTime
        (fun z : (CNF ℕ × ℕ) × List Bool => ofBits z.2)
        (encPair (encPair encCNF encUnary) encBits) encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.snd (encPair encCNF encUnary) encBits)
    have hcond2 := ComputableInPolyTime.binary_lt' hth hof
    have hvote : ComputableInPolyTime
        (fun z : (CNF ℕ × ℕ) × List Bool => voteReply (thresh z.1.1) z.2)
        (encPair (encPair encCNF encUnary) encBits) encBool :=
      hcond1.bool_or' hcond2
    have ha' := hacc.comp (ComputableInPolyTime.fst (encPair encCNF encUnary) encBits)
    exact hvote.ite' (ComputableInPolyTime.unary_add' ha' (.const 1)) ha'
  simpa only [stockVoteStep, Functor.map_map] using
    hq.map_with (f := fun p w => if voteReply (thresh p.1) w then p.2 + 1 else p.2) hpost

private theorem stockAmpQuery_ppt {β : Type} {encB : β ↪ List Bool}
    (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (hred_poly : ComputableInPolyTime red encCNF encB)
    (hthresh_poly : ComputableInPolyTime thresh encCNF encNat) :
    IsOraclePPTOn (encPair encCNF encUnary) encBool (stockAmpQuery encB red thresh) := by
  have hvoteStep_ppt := stockVoteStep_ppt red thresh hred_poly hthresh_poly
  have hcount : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 2 * p.2)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.snd _ _)
  have hstep : IsOraclePPTOn (encPair (encPair encCNF encUnary) encUnary) encUnary
      (fun pair => stockVoteStep encB red thresh pair.1.1 pair.2) :=
    hvoteStep_ppt.preprocess
      (((ComputableInPolyTime.fst encCNF encUnary).comp
        (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary))
  have hiter : IsOraclePPTOn (encPair encCNF encUnary) encUnary
      (fun pK => OracleComp.iterate (2 * pK.2) (stockVoteStep encB red thresh pK.1) 0) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth hcount (.const 0) hstep (.const 1)
      fun pK acc next hnext => by
        have hmem : next = acc + 1 ∨ next = acc := by
          simp only [stockVoteStep, OracleComp.support, OracleComp.supportWith_map,
            Set.mem_image] at hnext
          obtain ⟨w, _, rfl⟩ := hnext
          by_cases h : voteReply (thresh pK.1) w
          · left; simp [h]
          · right; simp [h]
        rcases hmem with rfl | rfl <;> simp [encUnary_apply]
  have hpost : ComputableInPolyTime (fun z : (CNF ℕ × ℕ) × ℕ => decide (z.1.2 < z.2))
      (encPair (encPair encCNF encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.snd encCNF encUnary).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact hiter.map_with (f := fun p cnt => decide (p.2 < cnt)) hpost

private theorem stockQueryStep_ppt
    (amp : CNF ℕ × ℕ → WordOracleComp Unit Bool)
    (qf : ((CNF ℕ × ℕ) × List Bool) × List Bool → CNF ℕ)
    (hamp_ppt : IsOraclePPTOn (encPair encCNF encUnary) encBool amp)
    (hqf_poly : ComputableInPolyTime qf
      (encPair (encPair (encPair encCNF encUnary) encBits) encBits) encCNF) :
    IsOraclePPTOn (encPair (encPair (encPair encCNF encUnary) encBits) encBits) encBits
      (fun pair => stockQueryStep amp qf pair.1 pair.2) := by
  have hN : ComputableInPolyTime
      (fun xr : (CNF ℕ × ℕ) × List Bool => (encPair encCNF encUnary xr.1).length)
      (encPair (encPair encCNF encUnary) encBits) encUnary := by fun_prop
  have hQ := unary_stockQCount.comp hN
  have hK_step : ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × List Bool) × List Bool =>
        4 * (stockQCount (encPair encCNF encUnary p.1.1).length + 4))
      (encPair (encPair (encPair encCNF encUnary) encBits) encBits) encUnary :=
    ComputableInPolyTime.unary_mul' (.const 4)
      (ComputableInPolyTime.unary_add'
        (hQ.comp (ComputableInPolyTime.fst (encPair (encPair encCNF encUnary) encBits) encBits))
        (.const 4))
  have hm := (hamp_ppt.preprocess (hqf_poly.prod hK_step)).map_with
    (f := fun p b => b :: p.2)
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd (encPair (encPair encCNF encUnary) encBits) encBits).comp
        (ComputableInPolyTime.fst _ _)))
  have heq : (fun pair : ((CNF ℕ × ℕ) × List Bool) × List Bool =>
      stockQueryStep amp qf pair.1 pair.2) =
      (fun pair => (fun b => b :: pair.2) <$> amp
        (qf pair,
          4 * (stockQCount (encPair encCNF encUnary pair.1.1).length + 4))) := by
    funext ⟨xr, ans⟩; rfl
  rw [heq]
  exact hm

private theorem stockRunQueries_ppt
    (amp : CNF ℕ × ℕ → WordOracleComp Unit Bool)
    (qf : ((CNF ℕ × ℕ) × List Bool) × List Bool → CNF ℕ)
    (hamp_ppt : IsOraclePPTOn (encPair encCNF encUnary) encBool amp)
    (hqf_poly : ComputableInPolyTime qf
      (encPair (encPair (encPair encCNF encUnary) encBits) encBits) encCNF) :
    IsOraclePPTOn (encPair (encPair encCNF encUnary) encBits) encBits
      (stockRunQueries amp qf) := by
  have hN : ComputableInPolyTime
      (fun xr : (CNF ℕ × ℕ) × List Bool => (encPair encCNF encUnary xr.1).length)
      (encPair (encPair encCNF encUnary) encBits) encUnary := by fun_prop
  have hQ := unary_stockQCount.comp hN
  have hstep := stockQueryStep_ppt amp qf hamp_ppt hqf_poly
  exact IsOraclePPTOn.iterateWith_of_bounded_growth hQ (.const []) hstep (.const 1)
    fun _ ans _ h => by
      simp only [stockQueryStep, OracleComp.support, OracleComp.supportWith_map,
        Set.mem_image] at h
      obtain ⟨b, _, rfl⟩ := h
      simp [encBits_apply]

private theorem stockMachine_isOraclePPTOn {β : Type} {encB : β ↪ List Bool}
    (gSAT : HashQuery (CNF ℕ × ℕ) → CNF ℕ) (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (hgSAT_poly : ComputableInPolyTime gSAT
      (encHashQuery (CNF ℕ × ℕ) (encPair encCNF encUnary)) encCNF)
    (hred_poly : ComputableInPolyTime red encCNF encB)
    (hthresh_poly : ComputableInPolyTime thresh encCNF encNat) :
    IsOraclePPTOn (encPair encCNF encUnary) encNat (stockMachine encB gSAT red thresh) := by
  have hrunQueries_ppt := stockRunQueries_ppt (stockAmpQuery encB red thresh)
    (stockQueryFormula gSAT) (stockAmpQuery_ppt red thresh hred_poly hthresh_poly)
    (stockQueryFormula_poly gSAT hgSAT_poly)
  have hN : ComputableInPolyTime (fun xp : CNF ℕ × ℕ => (encPair encCNF encUnary xp).length)
      (encPair encCNF encUnary) encUnary := by
    fun_prop
  have hsample : IsOraclePPTOn (encPair encCNF encUnary) encBits
      (fun xp => ProbOracleComp.sample
        (BitString.sampleList (stockRandLen (encPair encCNF encUnary xp).length))) :=
    (ComputableInPolyTime.sampleList (unary_stockRandLen.comp hN)).isOraclePPTOn
      (Operation := Unit)
  have hcomb : IsOraclePPTOn (encPair encCNF encUnary) encBits
      (fun xp => do
        let r ← ProbOracleComp.sample
          (BitString.sampleList (stockRandLen (encPair encCNF encUnary xp).length))
        stockRunQueries (stockAmpQuery encB red thresh) (stockQueryFormula gSAT) (xp, r)) :=
    hsample.bind_with hrunQueries_ppt
  have hpost : ComputableInPolyTime
      (fun z : (CNF ℕ × ℕ) × List Bool =>
        Stockmeyer.estimateOf sharpSATPairRel qStock z.1 z.2.reverse)
      (encPair (encPair encCNF encUnary) encBits) encNat :=
    computableInPolyTime_stockEstimateOf.comp
      ((ComputableInPolyTime.fst (encPair encCNF encUnary) encBits).prod
        (ComputableInPolyTime.bitsReverse.comp
          (ComputableInPolyTime.snd (encPair encCNF encUnary) encBits)))
  have hmapped := hcomb.map_with
    (f := fun xp ans => Stockmeyer.estimateOf sharpSATPairRel qStock xp ans.reverse) hpost
  have heq : stockMachine encB gSAT red thresh =
      fun xp => (fun ans => Stockmeyer.estimateOf sharpSATPairRel qStock xp ans.reverse) <$>
        (do
          let r ← ProbOracleComp.sample
            (BitString.sampleList (stockRandLen (encPair encCNF encUnary xp).length))
          stockRunQueries (stockAmpQuery encB red thresh) (stockQueryFormula gSAT) (xp, r)) := by
    funext xp
    simp only [stockMachine, bind_pure_comp, map_bind]
  rw [heq]
  exact hmapped

/-! ### Main theorem: `APReducible.of_SAT_threshold_gap` -/

/-- **Stockmeyer AP-reduction from a `SAT` threshold gap**: if `red` and `thresh` are
polynomial-time computable and satisfy `2 * thresh φ < g (red φ)` for satisfiable `φ` and
`2 * g (red φ) ≤ thresh φ` for unsatisfiable `φ`, then `SharpSAT ≤_AP g`. -/
theorem APReducible.of_SAT_threshold_gap {β : Type} {encB : β ↪ List Bool}
    {g : β → ℕ} (red : CNF ℕ → β) (thresh : CNF ℕ → ℕ)
    (hred_poly : ComputableInPolyTime red encCNF encB)
    (hthresh_poly : ComputableInPolyTime thresh encCNF encNat)
    (hgap : ∀ φ : CNF ℕ,
      (φ ∈ SAT → 2 * thresh φ < g (red φ)) ∧
      (φ ∉ SAT → 2 * g (red φ) ≤ thresh φ)) :
    APReducible encCNF encB SharpSAT g := by
  classical
  let encX := encPair encCNF encUnary
  -- Cook–Levin reduction of Stockmeyer's hashed lower-bound NP relation to `SAT`.
  obtain ⟨gSAT, hgSAT_poly, hgSAT_mem⟩ :=
    CookLevin.SAT_npHard (encHashQuery (CNF ℕ × ℕ) encX)
      sharpSATPairRel.hashQuery.language sharpSATPairRel.hashQuery.language_mem_NP
  let queryFormula := stockQueryFormula gSAT
  let voteStep := stockVoteStep encB red thresh
  let ampQuery := stockAmpQuery encB red thresh
  let queryStep := stockQueryStep ampQuery queryFormula
  let runQueries := stockRunQueries ampQuery queryFormula
  let M := stockMachine encB gSAT red thresh
  have hM_ppt : IsOraclePPTOn encX encNat M :=
    stockMachine_isOraclePPTOn gSAT red thresh hgSAT_poly hred_poly hthresh_poly
  -- Polynomial query-length bound for `ValidAPQueries`.
  obtain ⟨cG, dG, hGlen⟩ := hgSAT_poly.polyBounded_length.exists_le
  obtain ⟨cR, dR, hRlen⟩ := hred_poly.polyBounded_length.exists_le
  let cH : ℕ := 10000
  let dH : ℕ := 6
  have hHlen : ∀ (xp : CNF ℕ × ℕ) (r : List Bool) (idx : ℕ),
      idx ≤ stockQCount (encX xp).length →
      (encHashQuery (CNF ℕ × ℕ) encX (Stockmeyer.query sharpSATPairRel qStock (xp, r) idx)).length ≤
        cH * ((encX xp).length + 1) ^ dH :=
    fun xp r idx hidx => length_encHashQuery_stockQuery_le xp r idx hidx
  let C : ℕ := 2 * cR * ((cG + 1) * (cH + 1) ^ dG + 1) ^ dR + 20
  let D : ℕ := dH * dG * dR + 1
  have hquery_len : ∀ (xp : CNF ℕ × ℕ) (r ans : List Bool),
      (encPair encB encUnary (red (queryFormula ((xp, r), ans)), 2)).length ≤
        C * ((encX xp).length + 1) ^ D := by
    intro xp r ans
    set N := (encX xp).length
    have hidx_le : (if ans.length < stockQCount N then ans.length else 0) ≤ stockQCount N := by
      split_ifs with h <;> omega
    have hqH := hHlen xp r _ hidx_le
    have hψ : (encCNF (queryFormula ((xp, r), ans))).length ≤
        cG * (cH * (N + 1) ^ dH + 1) ^ dG :=
      (hGlen _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hqH 1) _))
    have hred : (encB (red (queryFormula ((xp, r), ans)))).length ≤
        cR * (cG * (cH * (N + 1) ^ dH + 1) ^ dG + 1) ^ dR :=
      (hRlen _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hψ 1) _))
    have hpair : (encPair encB encUnary (red (queryFormula ((xp, r), ans)), 2)).length ≤
        2 * (encB (red (queryFormula ((xp, r), ans)))).length + 10 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    exact hpair.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hred) 10).trans
      (poly_comp3_bound cH dH cG dG cR dR N))
  refine ⟨M, C, D, hM_ppt, ?_, ?_⟩
  · -- `ValidAPQueries`
    intro φ p _
    dsimp only [M, stockMachine, stockRunQueries, stockQueryStep, stockAmpQuery, stockVoteStep]
    refine validAPQueries_bind (validAPQueries_sample encB _ _) fun r => ?_
    refine validAPQueries_bind ?_ (fun _ => validAPQueries_pure encB _ _)
    refine validAPQueries_iterate (fun ans => ?_) _ []
    refine validAPQueries_map _ (validAPQueries_map _ ?_)
    refine validAPQueries_iterate (fun acc => ?_) _ 0
    refine validAPQueries_map _ (validAPQueries_map _ ?_)
    exact validAPQueries_query (by norm_num : 0 < 2) (hquery_len (φ, p) r ans)
  · -- Accuracy: failure probability `≤ 1/8 + 1/8 = 1/4`.
    intro O hOras φ p hp
    set xp : CNF ℕ × ℕ := (φ, p)
    set N := (encX xp).length
    set Q := stockQCount N
    set K := 4 * (Q + 4)
    -- Step 1: per-query error of `ampQuery (ψ, K)` is at most `1 / (8 * (Q + 1))`.
    have hamp_err : ∀ ψ : CNF ℕ,
        ((evalWordOracle O (ampQuery (ψ, K))).toOuterMeasure
          {b | b ≠ decide (ψ ∈ SAT)}).toReal ≤ 1 / (8 * ((Q + 1 : ℕ) : ℝ)) := by
      intro ψ
      set stepB : WordOracleComp Unit Bool :=
        (fun w => voteReply (thresh ψ) (List.take ((encNat (thresh ψ)).length + 1) w)) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encPair encB encUnary (red ψ, 2))
      have hstep_eq : stockVoteStep encB red thresh ψ =
          fun acc => (fun b => if b then acc + 1 else acc) <$> stepB := by
        funext acc
        simp only [stockVoteStep, stepB, Functor.map_map]
      have heval_amp : evalWordOracle O (ampQuery (ψ, K)) =
          (Probability.PMF.iid (evalWordOracle O stepB) (2 * K)).map
            (fun v => decide (K < (Finset.univ.filter fun i : Fin (2 * K) => v i =
              true).card)) := by
        dsimp only [ampQuery, stockAmpQuery]
        rw [evalWordOracle_map, hstep_eq, evalWordOracle_iterate_count, PMF.map_comp]
        congr 1; funext v; simp
      rw [heval_amp, PMF.toOuterMeasure_map_apply]
      set target := decide (ψ ∈ SAT)
      let bad : Bool → Bool := fun b => b != target
      have hbad_p : (((evalWordOracle O stepB).map bad) true).toReal ≤ 1 / 4 := by
        have hstepB_eval : evalWordOracle O stepB =
            (O (encPair encB encUnary (red ψ, 2))).map
              (fun w => voteReply (thresh ψ) (List.take ((encNat (thresh ψ)).length + 1) w)) := by
          dsimp only [stepB]
          rw [evalWordOracle_map, evalWordOracle_query]
        rw [hstepB_eval, PMF.map_comp]
        have hras := hOras (red ψ) 2 (by norm_num)
        have hcompl := PMF.toOuterMeasure_toReal_add_compl
          (O (encPair encB encUnary (red ψ, 2)))
          {w | ∃ Y : ℕ, w = encNat Y ∧ ApproxExp (g (red ψ)) 2 Y}
        have hsub :
            (bad ∘ fun w => voteReply (thresh ψ) (List.take ((encNat (thresh ψ)).length + 1) w)) ⁻¹'
              {true} ⊆
            {w | ∃ Y : ℕ, w = encNat Y ∧ ApproxExp (g (red ψ)) 2 Y}ᶜ := by
          intro w hw
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, bad] at hw
          rintro ⟨Y, rfl, happrox⟩
          rw [voteReply_take_encNat] at hw
          have hth := threshold_of_approxExp_two (thresh := thresh ψ) happrox
          by_cases hsat : ψ ∈ SAT
          · have hgt : thresh ψ < Y := hth.1 ((hgap ψ).1 hsat)
            simp [target, hsat, hgt] at hw
          · have hle : Y ≤ thresh ψ := hth.2 ((hgap ψ).2 hsat)
            have hnot : ¬ thresh ψ < Y := not_lt.mpr hle
            simp [target, hsat, hnot] at hw
        have hmeas : (((O (encPair encB encUnary (red ψ, 2))).map
            (bad ∘ fun w => voteReply (thresh ψ) (List.take ((encNat (thresh ψ)).length + 1) w)))
            true).toReal ≤
            ((O (encPair encB encUnary (red ψ, 2))).toOuterMeasure
              {w | ∃ Y : ℕ, w = encNat Y ∧ ApproxExp (g (red ψ)) 2 Y}ᶜ).toReal := by
          rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
          exact PMF.toOuterMeasure_toReal_mono _ hsub
        linarith
      have hiid := Probability.PMF.iid_card_ge_le (q := (evalWordOracle O stepB).map bad)
        (ε := 1 / 4) hbad_p (by norm_num) K
      rw [Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply] at hiid
      have hpow : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ K ≤ 1 / (8 * ((Q + 1 : ℕ) : ℝ)) := by
        have h4 : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ 4 ≤ 1 / 2 := by norm_num
        have h1 : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ K ≤ (1 / 2 : ℝ) ^ (Q + 4) := by
          dsimp only [K]; rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) h4 (Q + 4)
        have h2 : (8 * (Q + 1) : ℕ) ≤ 2 ^ (Q + 4) := by
          have hQ2 : Q + 1 ≤ 2 ^ Q := Nat.succ_le_of_lt Nat.lt_two_pow_self
          calc 8 * (Q + 1) ≤ 8 * 2 ^ Q := Nat.mul_le_mul_left 8 hQ2
            _ ≤ 16 * 2 ^ Q := by omega
            _ = 2 ^ (Q + 4) := by rw [pow_add]; ring
        have h2R : (8 * ((Q + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (Q + 4) := by exact_mod_cast h2
        have h3 : (1 / 2 : ℝ) ^ (Q + 4) ≤ 1 / (8 * ((Q + 1 : ℕ) : ℝ)) := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) h2R
        exact h1.trans h3
      refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans (hiid.trans hpow)
      intro v hv
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * K)))) (fun i => v i = true)
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      cases ht : target
      · have hgt : K < (Finset.univ.filter fun i : Fin (2 * K) => v i = true).card := by
          simpa [ht] using hv
        have heq : (Finset.univ.filter fun i => bad (v i) = true) =
            (Finset.univ.filter fun i => v i = true) := by ext i; simp [bad, ht]
        rw [heq]; omega
      · have hle : (Finset.univ.filter fun i : Fin (2 * K) => v i = true).card ≤ K := by
          simpa [ht] using hv
        have heq : (Finset.univ.filter fun i => bad (v i) = true) =
            (Finset.univ.filter fun i => ¬ v i = true) := by ext i; cases v i <;> simp [bad, ht]
        rw [heq]; omega
    -- Step 2: for any fixed random string `r`, `runQueries (xp, r)` agrees with
    -- `(Stockmeyer.answers ... (xp, r)).reverse` except with probability at most `1 / 8`.
    have hrun_err : ∀ r : List Bool,
        ((evalWordOracle O (runQueries (xp, r))).toOuterMeasure
          {ans | ans ≠ (Stockmeyer.answers sharpSATPairRel qStock (xp, r)).reverse}).toReal ≤
          1 / 8 := by
      intro r
      let targetAns (n : ℕ) : List Bool :=
        ((List.range n).map fun idx =>
          decide (Stockmeyer.query sharpSATPairRel qStock (xp, r) idx ∈
            sharpSATPairRel.hashQuery.language)).reverse
      have hiter_err : ∀ n ≤ Q,
          ((evalWordOracle O (OracleComp.iterate n (queryStep (xp, r)) [])).toOuterMeasure
            {ans | ans ≠ targetAns n}).toReal ≤ (n : ℝ) * (1 / (8 * ((Q + 1 : ℕ) : ℝ))) := by
        intro n
        induction n with
        | zero =>
          intro _
          simp [OracleComp.iterate, evalWordOracle_pure, PMF.toOuterMeasure_pure_apply, targetAns]
        | succ n ih =>
          intro hleQ
          rw [OracleComp.iterate_succ]
          rw [evalWordOracle_bind]
          have hstep_err : ∀ ans ∈ ({targetAns n} : Set (List Bool)),
              ((evalWordOracle O (queryStep (xp, r) ans)).toOuterMeasure
                {ans' | ans' ≠ targetAns (n + 1)}).toReal ≤ 1 / (8 * ((Q + 1 : ℕ) : ℝ)) := by
            intro ans hans
            rw [Set.mem_singleton_iff] at hans
            subst hans
            have hlen : (targetAns n).length = n := by simp [targetAns]
            have hltQ : (targetAns n).length < Q := by omega
            have hqf : stockQueryFormula gSAT ((xp, r), targetAns n) =
                gSAT (Stockmeyer.query sharpSATPairRel qStock (xp, r) n) := by
              dsimp only [stockQueryFormula]
              rw [hlen]
              have hltQ' : n < stockQCount ((encPair encCNF encUnary) xp).length := by
                change n < Q; omega
              simp only [hltQ', ↓reduceIte]
            dsimp only [queryStep, stockQueryStep, queryFormula]
            rw [hqf, evalWordOracle_map, PMF.toOuterMeasure_map_apply]
            refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans (hamp_err _)
            intro b hb
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hb ⊢
            intro hbeq
            apply hb
            simp only [targetAns, List.range_succ, List.map_append, List.map_singleton,
              List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append]
            rw [hbeq, decide_eq_decide.mpr (hgSAT_mem _)]
          have hbound := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
            (p := evalWordOracle O (OracleComp.iterate n (queryStep (xp, r)) []))
            (kernel := fun ans => evalWordOracle O (queryStep (xp, r) ans))
            (pre := {targetAns n}) (failure := {ans' | ans' ≠ targetAns (n + 1)})
            (error := 1 / (8 * ((Q + 1 : ℕ) : ℝ)))
            (by positivity) (fun ans _ h => hstep_err ans h)
          have hcomp : ({targetAns n}ᶜ : Set (List Bool)) = {ans | ans ≠ targetAns n} := rfl
          rw [hcomp] at hbound
          have hih := ih (by omega)
          push_cast at hbound hih ⊢
          linarith
      have hQerr := hiter_err Q le_rfl
      have hQ_ans : targetAns Q = (Stockmeyer.answers sharpSATPairRel qStock (xp, r)).reverse := by
        simp only [targetAns, Q, stockQCount_eq, Stockmeyer.answers, stockTupleLen, stockTrials]
        rfl
      rw [hQ_ans] at hQerr
      have hle : (Q : ℝ) * (1 / (8 * ((Q + 1 : ℕ) : ℝ))) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; linarith
      exact hQerr.trans hle
    -- Step 3: combine with Stockmeyer's random-string accuracy bound.
    have hM_eval : evalWordOracle O (M xp) =
        (BitString.uniformList (stockRandLen N)).bind fun r =>
          (evalWordOracle O (runQueries (xp, r))).map fun ans_rev =>
            Stockmeyer.estimateOf sharpSATPairRel qStock xp ans_rev.reverse := by
      dsimp only [M, stockMachine]
      rw [evalWordOracle_bind, evalWordOracle_sample, BitString.eval_sampleList]
      congr 1; funext r
      rw [evalWordOracle_bind]
      simp only [evalWordOracle_pure]
      rfl
    rw [hM_eval]
    set GoodR : Set (List Bool) :=
      {r | ApproxExp (SharpSAT φ) p (Stockmeyer.estimator sharpSATPairRel qStock (xp, r))}
    have hgoodR_prob : ((BitString.uniformList (stockRandLen N)).toOuterMeasure GoodRᶜ).toReal ≤
        1 / 8 := by
      have hdens := Stockmeyer.one_sub_inv_two_pow_le_dens_estimator sharpSATPairRel qStock xp
        (by simp [qStock])
      have hdens_sub :
          Finset.dens {r : BitString (stockRandLen N) |
            (sharpSATPairRel.witnessSet xp).card ≤
              Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) ∧
            qStock.eval N * Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) ≤
              (qStock.eval N + 1) * (sharpSATPairRel.witnessSet xp).card} ≤
          Finset.dens {r : BitString (stockRandLen N) | List.ofFn r ∈ GoodR} := by
        refine Finset.dens_le_dens fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodR, Set.mem_ofPred_eq] at hr ⊢
        obtain ⟨hlo, hhi⟩ := hr
        rw [card_witnessSet_sharpSATPairRel] at hlo hhi
        simp only [qStock, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hhi
        have hp_le_N : p ≤ N := by
          simp only [N, xp, encX, length_encPair, encUnary_apply, List.length_replicate]; omega
        have hloR : (SharpSAT φ : ℝ) ≤
            Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) := by exact_mod_cast hlo
        have hhiR : ((N + 1 : ℕ) : ℝ) *
            Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) ≤
            ((N + 2 : ℕ) : ℝ) * SharpSAT φ := by exact_mod_cast hhi
        have hppos : (0 : ℝ) < p := by exact_mod_cast hp
        have hN1pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
        constructor
        · have hexp_le : Real.exp (-(1 / (p : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [div_nonneg zero_le_one hppos.le])
          calc Real.exp (-(1 / (p : ℝ))) * SharpSAT φ
              ≤ 1 * SharpSAT φ := mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
            _ = SharpSAT φ := one_mul _
            _ ≤ _ := hloR
        · have h1p : (1 : ℝ) + 1 / (N + 1 : ℕ) ≤ 1 + 1 / p := by
            gcongr
            exact_mod_cast (show p ≤ N + 1 by omega)
          have hexp : (1 : ℝ) + 1 / p ≤ Real.exp (1 / (p : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (p : ℝ))]
          have hEst_le : (Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) : ℝ) ≤
              (1 + 1 / ((N + 1 : ℕ) : ℝ)) * SharpSAT φ := by
            rw [add_mul, one_mul, one_div_mul_eq_div]
            have hdiv : ((N + 1 : ℕ) : ℝ) *
                Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) ≤
                ((N + 1 : ℕ) : ℝ) * (SharpSAT φ + (SharpSAT φ : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
              rw [mul_add, mul_div_cancel₀ _ hN1pos.ne']
              push_cast at hhiR ⊢
              linarith
            exact le_of_mul_le_mul_left hdiv hN1pos
          calc (Stockmeyer.estimator sharpSATPairRel qStock (xp, List.ofFn r) : ℝ)
              ≤ (1 + 1 / ((N + 1 : ℕ) : ℝ)) * SharpSAT φ := hEst_le
            _ ≤ (1 + 1 / (p : ℝ)) * SharpSAT φ :=
                mul_le_mul_of_nonneg_right h1p (Nat.cast_nonneg _)
            _ ≤ Real.exp (1 / (p : ℝ)) * SharpSAT φ :=
                mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
      have hgood_ge : (1 : ℝ) - ((2 : ℝ) ^ (N + 2))⁻¹ ≤
          ((BitString.uniformList (stockRandLen N)).toOuterMeasure GoodR).toReal := by
        have h1 : (1 - ((2 : ℚ≥0) ^ (N + 2))⁻¹ : ℚ≥0) ≤
            Finset.dens {r : BitString (stockRandLen N) | List.ofFn r ∈ GoodR} :=
          hdens.trans hdens_sub
        have h1R : ((1 - ((2 : ℚ≥0) ^ (N + 2))⁻¹ : ℚ≥0) : ℝ) ≤
            (Finset.dens {r : BitString (stockRandLen N) | List.ofFn r ∈ GoodR} : ℝ) := by
          exact_mod_cast h1
        have hinv_le1 : ((2 : ℚ≥0) ^ (N + 2))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        rw [NNRat.cast_sub hinv_le1, NNRat.cast_one, NNRat.cast_inv, NNRat.cast_pow,
          NNRat.cast_ofNat] at h1R
        have hu : ((BitString.uniformList (stockRandLen N)).toOuterMeasure GoodR).toReal =
            (Finset.dens {r : BitString (stockRandLen N) | List.ofFn r ∈ GoodR} : ℝ) := by
          rw [BitString.uniformList, PMF.toOuterMeasure_map_apply,
            Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
          simp only [Finset.dens, Set.mem_preimage, NNRat.cast_div, NNRat.cast_natCast]
        rw [hu]
        exact h1R
      have hN1 : 1 ≤ N := by
        simp only [N, encX, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hinv8 : ((2 : ℝ) ^ (N + 2))⁻¹ ≤ 1 / 8 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (N + 2) := pow_le_pow_right₀ (by norm_num) (by omega))
      have hcompl := PMF.toOuterMeasure_toReal_add_compl
        (BitString.uniformList (stockRandLen N)) GoodR
      linarith
    have hfail := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (p := BitString.uniformList (stockRandLen N))
      (kernel := fun r => (evalWordOracle O (runQueries (xp, r))).map fun ans_rev =>
        Stockmeyer.estimateOf sharpSATPairRel qStock xp ans_rev.reverse)
      (pre := GoodR)
      (failure := {Y | ApproxExp (SharpSAT φ) p Y}ᶜ)
      (error := 1 / 8)
      (by norm_num)
      (fun r _ hr => by
        rw [PMF.toOuterMeasure_map_apply]
        refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans (hrun_err r)
        intro ans hans
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hans ⊢
        intro heq
        apply hans
        rw [heq, List.reverse_reverse]
        exact hr)
    have hcompl := PMF.toOuterMeasure_toReal_add_compl
      ((BitString.uniformList (stockRandLen N)).bind fun r =>
        (evalWordOracle O (runQueries (xp, r))).map fun ans_rev =>
          Stockmeyer.estimateOf sharpSATPairRel qStock xp ans_rev.reverse)
      {Y | ApproxExp (SharpSAT φ) p Y}
    linarith

end Papers.arxiv_1001_4987
