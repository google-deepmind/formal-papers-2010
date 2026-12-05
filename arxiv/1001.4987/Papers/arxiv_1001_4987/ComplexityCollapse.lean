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

public import CslibFrontier.Computability.Complexity.Classes.FPRAS
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Logics.Propositional.CNF.Restrict
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import Papers.arxiv_1001_4987.APReduction

/-!
# Self-reducibility of SAT and complexity collapses to NP = RP

This module proves the classical complexity-theoretic collapses needed for inapproximability
under `NP ≠ RP`:

* `SAT ∈ BPP → SAT ∈ RP` via downward self-reducibility of `SAT` (`CNF.restrict`) with amplified
  `BPP` queries and deterministic assignment verification.
* `SAT ∈ BPP → NP = RP` (for every type and encoding).
* `#SAT ∈ FPRAS → NP = RP` (since an FPRAS for `#SAT` with relative error `1 / 2` decides `SAT`
  with bounded error).

## Main results

* `Papers.arxiv_1001_4987.SAT_mem_RP_of_SAT_mem_BPP`: `SAT ∈ BPP` implies `SAT ∈ RP`.
* `Papers.arxiv_1001_4987.NP_eq_RP_of_SAT_mem_BPP`: `SAT ∈ BPP` implies `NP = RP`.
* `Papers.arxiv_1001_4987.NP_eq_RP_of_SharpSAT_mem_FPRAS`: `#SAT ∈ FPRAS` implies `NP = RP`.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Probability Cslib.Logic.PL
open Turing.MultiTapeTM

/-- Internal state of the `SAT` downward self-reduction search loop. -/
private structure SearchState where
  cur : CNF ℕ
  vars : List ℕ
  vals : List (ℕ × Bool)

private enc_structure encSearchState : SearchState where
  cur : encCNF,
  vars : (encList encNat),
  vals : (encList (encPair encNat encBool))

private theorem computableInPolyTime_restrict :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Bool => p.1.1.restrict p.1.2 p.2)
      (encPair (encPair encCNF encNat) encBool) encCNF := by
  have h1 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × Bool =>
        p.1.1.filter fun c => decide ((p.1.2, p.2) ∉ c))
      (encPair (encPair encCNF encNat) encBool) encCNF := by
    refine ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) ?_
    have hlit : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × Bool) × Clause ℕ => (q.1.1.2, q.1.2))
        (encPair (encPair (encPair encCNF encNat) encBool) (encList (encPair encNat encBool)))
        (encPair encNat encBool) :=
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.decide_not
      (ComputableInPolyTime.decide_mem (ComputableInPolyTime.snd _ _) hlit)
  refine ComputableInPolyTime.mapWithInput h1 ?_
  refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _) ?_
  have hlit : ComputableInPolyTime
      (fun q : (((CNF ℕ × ℕ) × Bool) × Clause ℕ) × Literal ℕ => (q.1.1.1.2, !q.1.1.2))
      (encPair (encPair (encPair (encPair encCNF encNat) encBool)
        (encList (encPair encNat encBool))) (encPair encNat encBool))
      (encPair encNat encBool) :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  exact ComputableInPolyTime.decide_not
    ((ComputableInPolyTime.snd _ _).decide_eq' hlit)

private theorem length_encCNF_restrict_le (φ : CNF ℕ) (v : ℕ) (b : Bool) :
    (encCNF (φ.restrict v b)).length ≤ (encCNF φ).length := by
  have hsub : ∀ {α : Type} (enc : α ↪ List Bool) (l : List α) (p : α → Bool),
      (encList enc (l.filter p)).length ≤ (encList enc l).length := by
    intro α enc l p
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.filter_cons]
      split_ifs <;> simp only [encList_cons, List.length_append] <;> omega
  have hmap : ∀ (l : CNF ℕ),
      (encCNF (l.map fun c => c.filter fun lit => decide (lit ≠ (v, !b)))).length ≤
        (encCNF l).length := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      have hc := hsub (encPair encNat encBool) c (fun lit => decide (lit ≠ (v, !b)))
      change (encList (encList (encPair encNat encBool))
          ((c.filter fun lit => decide (lit ≠ (v, !b))) ::
            l.map fun c => c.filter fun lit => decide (lit ≠ (v, !b)))).length ≤
        (encList (encList (encPair encNat encBool)) (c :: l)).length
      simp only [encList_cons, List.length_append, length_frame]
      have hih : (encList (encList (encPair encNat encBool))
          (l.map fun c => c.filter fun lit => decide (lit ≠ (v, !b)))).length ≤
          (encList (encList (encPair encNat encBool)) l).length := ih
      omega
  exact (hmap _).trans (hsub _ φ _)

/-- Look up a variable in a partial assignment list `vals : List (ℕ × Bool)`. -/
private def lookupAssign (vals : List (ℕ × Bool)) (v : ℕ) : Bool :=
  match vals.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => false

private theorem lookupAssign_cons (v u : ℕ) (b : Bool) (vals : List (ℕ × Bool)) :
    lookupAssign ((v, b) :: vals) u = if v = u then b else lookupAssign vals u := by
  unfold lookupAssign
  by_cases h : v = u
  · subst h; simp
  · simp [h]

private theorem computableInPolyTime_lookupAssign :
    ComputableInPolyTime (fun q : List (ℕ × Bool) × ℕ => lookupAssign q.1 q.2)
      (encPair (encList (encPair encNat encBool)) encNat) encBool := by
  have hfind : ComputableInPolyTime
      (fun q : List (ℕ × Bool) × ℕ => q.1.find? (fun e => e.1 == q.2))
      (encPair (encList (encPair encNat encBool)) encNat)
      (encOption (encPair encNat encBool)) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst _ _) ?_
    have h1 : ComputableInPolyTime
        (fun r : (List (ℕ × Bool) × ℕ) × (ℕ × Bool) => r.2.1)
        (encPair (encPair (encList (encPair encNat encBool)) encNat)
          (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime
        (fun r : (List (ℕ × Bool) × ℕ) × (ℕ × Bool) => r.1.2)
        (encPair (encPair (encList (encPair encNat encBool)) encNat)
          (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact (h1.decide_eq' h2).of_enc_eq fun r => by
      by_cases h : r.2.1 = r.1.2 <;> simp [h]
  have hgetD := (ComputableInPolyTime.optionGetD (encPair encNat encBool)).comp
    (hfind.prod (.const (0, false)))
  have hres := (ComputableInPolyTime.snd encNat encBool).comp hgetD
  refine hres.of_enc_eq fun q => ?_
  unfold lookupAssign
  cases h : q.1.find? (fun e => e.1 == q.2) <;> simp [h]

private theorem computableInPolyTime_eval_lookupAssign :
    ComputableInPolyTime
      (fun p : CNF ℕ × SearchState => p.1.eval (lookupAssign p.2.vals))
      (encPair encCNF encSearchState) encBool := by
  have hvals : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.vals)
      (encPair encCNF encSearchState) (encList (encPair encNat encBool)) :=
    encSearchState_vals_polyTime (ComputableInPolyTime.snd _ _)
  let encS := encPair encCNF encSearchState
  let encC := encList (encPair encNat encBool)
  let encL := encPair encNat encBool
  have hlit : ComputableInPolyTime
      (fun r : ((CNF ℕ × SearchState) × Clause ℕ) × Literal ℕ =>
        lookupAssign r.1.1.2.vals r.2.1 == r.2.2)
      (encPair (encPair encS encC) encL) encBool := by
    have hval : ComputableInPolyTime
        (fun r : ((CNF ℕ × SearchState) × Clause ℕ) × Literal ℕ =>
          lookupAssign r.1.1.2.vals r.2.1)
        (encPair (encPair encS encC) encL) encBool :=
      computableInPolyTime_lookupAssign.comp
        ((hvals.comp ((ComputableInPolyTime.fst encS encC).comp
            (ComputableInPolyTime.fst (encPair encS encC) encL))).prod
          ((ComputableInPolyTime.fst encNat encBool).comp
            (ComputableInPolyTime.snd (encPair encS encC) encL)))
    have hpol : ComputableInPolyTime
        (fun r : ((CNF ℕ × SearchState) × Clause ℕ) × Literal ℕ => r.2.2)
        (encPair (encPair encS encC) encL) encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp
        (ComputableInPolyTime.snd (encPair encS encC) encL)
    exact (hval.decide_eq' hpol).of_enc_eq fun r => by
      by_cases h : lookupAssign r.1.1.2.vals r.2.1 = r.2.2 <;> simp [h]
  have hclause : ComputableInPolyTime
      (fun r : (CNF ℕ × SearchState) × Clause ℕ =>
        r.2.eval (lookupAssign r.1.2.vals))
      (encPair encS encC) encBool := by
    have hany : ComputableInPolyTime
        (fun r : (CNF ℕ × SearchState) × Clause ℕ =>
          r.2.any fun lit => lookupAssign r.1.2.vals lit.1 == lit.2)
        (encPair encS encC) encBool :=
      ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd encS encC) hlit
    refine hany.of_enc_eq fun r => ?_
    congr 1
  have hall : ComputableInPolyTime
      (fun p : CNF ℕ × SearchState => p.1.all fun c => c.eval (lookupAssign p.2.vals))
      encS encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst encCNF encSearchState) hclause
  refine hall.of_enc_eq fun p => ?_
  simp [CNF.eval]

/-- If `SAT ∈ BPP`, then `SAT ∈ RP` (by standard downward self-reducibility of `SAT`). -/
theorem SAT_mem_RP_of_SAT_mem_BPP (hBPP : SAT ∈ BPP encCNF) : SAT ∈ RP encCNF := by
  classical
  obtain ⟨M, hMPPT, hMyes, hMno⟩ :=
    mem_PromiseBPP_iff_exists_isPPTOn.mp (ofSet_mem_PromiseBPP.mpr hBPP)
  let M_amp : ℕ × CNF ℕ → ProbComp Bool := fun kp =>
    (fun bs => decide (6 * kp.1 < bs.count true)) <$>
      OracleComp.iterate (2 * (6 * kp.1)) (fun acc => (· :: acc) <$> M kp.2) []
  have hMamp_ppt : IsPPTOn (encPair encUnary encCNF) encBool M_amp := by
    have hk : ComputableInPolyTime (fun kp : ℕ × CNF ℕ => kp.1)
        (encPair encUnary encCNF) encUnary :=
      ComputableInPolyTime.fst _ _
    have hcount : ComputableInPolyTime (fun kp : ℕ × CNF ℕ => 2 * (6 * kp.1))
        (encPair encUnary encCNF) encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.unary_mul' (.const 6) hk)
    have hstep : IsPPTOn (encPair (encPair encUnary encCNF) encBits) encBits
        (fun pair => (· :: pair.2) <$> M pair.1.2) :=
      (hMPPT.preprocess
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).map_with
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hiter : IsPPTOn (encPair encUnary encCNF) encBits
        (fun kp => OracleComp.iterate (2 * (6 * kp.1)) (fun acc => (· :: acc) <$> M kp.2) []) :=
      IsPPTOn.iterateWith_of_bounded_growth hcount (.const []) hstep (.const 1) fun _ acc _ hn => by
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hn
        obtain ⟨b, _, rfl⟩ := hn
        simp [encBits_apply]
    have hpost : ComputableInPolyTime
        (fun pair : (ℕ × CNF ℕ) × List Bool => decide (6 * pair.1.1 < pair.2.count true))
        (encPair (encPair encUnary encCNF) encBits) encBool :=
      ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.unary_mul' (.const 6) (hk.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.bitsCountWithInput (ComputableInPolyTime.snd _ _) (.const true))
    exact hiter.map_with hpost
  have hMamp_err : ∀ (k : ℕ) (ψ : CNF ℕ),
      ((ProbComp.eval (M_amp (k, ψ))).toOuterMeasure
        {b | b ≠ decide (ψ ∈ SAT)}).toReal ≤ (1 / 2 : ℝ) ^ k := by
    intro k ψ
    have hpow : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * k) ≤ (1 / 2 : ℝ) ^ k := by
      have h6 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 6 ≤ 1 / 2 := by norm_num
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h6 k
    dsimp only [M_amp]
    rw [ProbComp.eval_map, eval_iterate_cons_eq_iid, PMF.map_comp, Function.comp_def,
      PMF.toOuterMeasure_map_apply]
    set target := decide (ψ ∈ SAT)
    let bad : Bool → Bool := fun b => b != target
    have hbad_p : (((ProbComp.eval (M ψ)).map bad) true).toReal ≤ 1 / 3 := by
      have h1 : (((ProbComp.eval (M ψ)).map bad) true).toReal =
          ((ProbComp.eval (M ψ)) (!target)).toReal := by
        rw [PMF.map_apply, tsum_bool]
        cases ht : target <;> simp [bad, ht]
      rw [h1]
      have hsum : ((ProbComp.eval (M ψ)) true).toReal +
          ((ProbComp.eval (M ψ)) false).toReal = 1 := by
        have ht := (ProbComp.eval (M ψ)).tsum_coe
        rw [tsum_bool] at ht
        have h1 := congrArg ENNReal.toReal ht
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h1
        linarith
      by_cases hsat : ψ ∈ SAT
      · have htarget : target = true := decide_eq_true hsat
        rw [htarget, Bool.not_true]
        have hy := hMyes ψ hsat
        change 2 / 3 ≤ ((ProbComp.eval (M ψ)) true).toReal at hy
        linarith
      · have htarget : target = false := decide_eq_false hsat
        rw [htarget, Bool.not_false]
        have hn := hMno ψ hsat
        rw [ProbComp.probability_not] at hn
        linarith
    have hiid := Probability.PMF.iid_card_ge_le (q := (ProbComp.eval (M ψ)).map bad)
      (ε := 1 / 3) hbad_p (by norm_num) (6 * k)
    rw [Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply] at hiid
    refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans (hiid.trans hpow)
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.count_reverse] at hv ⊢
    have hof : ∀ {n : ℕ} (w : Fin n → Bool),
        (List.ofFn w).count true = (Finset.univ.filter fun i => w i = true).card := by
      intro n w
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        cases w 0 <;> simp [ih]
    have hcnt := hof v
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * (6 * k))))) (fun i => v i = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    cases ht : target
    · have hgt : 6 * k < (List.ofFn v).count true := by simpa [ht] using hv
      have heq : (Finset.univ.filter fun i => bad (v i) = true) =
          (Finset.univ.filter fun i => v i = true) := by ext i; simp [bad, ht]
      rw [heq]; omega
    · have hle : (List.ofFn v).count true ≤ 6 * k := by simpa [ht] using hv
      have heq : (Finset.univ.filter fun i => bad (v i) = true) =
          (Finset.univ.filter fun i => ¬ v i = true) := by ext i; cases v i <;> simp [bad, ht]
      rw [heq]; omega
  let step : CNF ℕ → SearchState → ProbComp SearchState := fun φ st =>
    match st.vars with
    | [] => pure st
    | v :: rest => do
      let b ← M_amp ((encCNF φ).length + 2, st.cur.restrict v true)
      pure ⟨st.cur.restrict v b, rest, (v, b) :: st.vals⟩
  let searchProg : CNF ℕ → ProbComp Bool := fun φ => do
    let final ← OracleComp.iterate φ.distinctVars.length (step φ) ⟨φ, φ.distinctVars, []⟩
    pure (φ.eval (lookupAssign final.vals))
  have hsearch_ppt : IsPPTOn encCNF encBool searchProg := by
    have hcount : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
      (ComputableInPolyTime.length encNat).comp SAT.computableInPolyTime_distinctVars
    have hinit : ComputableInPolyTime (fun φ : CNF ℕ => (⟨φ, φ.distinctVars, []⟩ : SearchState))
        encCNF encSearchState :=
      encSearchState_mk_polyTime ComputableInPolyTime.id'
        SAT.computableInPolyTime_distinctVars (.const [])
    have hstep_ppt : IsPPTOn (encPair encCNF encSearchState) encSearchState
        (fun pair => step pair.1 pair.2) := by
      let PEnc := encPair encCNF encSearchState
      have hφ : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.1) PEnc encCNF :=
        ComputableInPolyTime.fst _ _
      have hst : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2) PEnc encSearchState :=
        ComputableInPolyTime.snd _ _
      have hcur : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.cur) PEnc encCNF :=
        encSearchState_cur_polyTime hst
      have hvars : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.vars)
          PEnc (encList encNat) :=
        encSearchState_vars_polyTime hst
      have hvals : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.vals)
          PEnc (encList (encPair encNat encBool)) :=
        encSearchState_vals_polyTime hst
      have hempty : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.vars.isEmpty)
          PEnc encBool :=
        (ComputableInPolyTime.listIsEmpty (encA := encNat) (encL := encList encNat)).comp hvars
      have hhead : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.vars.headD 0)
          PEnc encNat :=
        (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hvars
      have htail : ComputableInPolyTime (fun p : CNF ℕ × SearchState => p.2.vars.tail)
          PEnc (encList encNat) :=
        (ComputableInPolyTime.listTail encNat).comp hvars
      have hk : ComputableInPolyTime (fun p : CNF ℕ × SearchState => (encCNF p.1).length + 2)
          PEnc encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.length_bits.comp (hφ.of_enc_eq fun _ => rfl)) (.const 2)
      have hrestT : ComputableInPolyTime
          (fun p : CNF ℕ × SearchState => p.2.cur.restrict (p.2.vars.headD 0) true) PEnc encCNF :=
        computableInPolyTime_restrict.comp ((hcur.prod hhead).prod (.const true))
      have hbranch : IsPPTOn PEnc encSearchState (fun p => do
          let b ← M_amp ((encCNF p.1).length + 2, p.2.cur.restrict (p.2.vars.headD 0) true)
          pure (⟨p.2.cur.restrict (p.2.vars.headD 0) b, p.2.vars.tail,
            (p.2.vars.headD 0, b) :: p.2.vals⟩ : SearchState)) := by
        simp only [bind_pure_comp]
        refine (hMamp_ppt.preprocess (hk.prod hrestT)).map_with ?_
        have hcur' := hcur.comp (ComputableInPolyTime.fst PEnc encBool)
        have hhead' := hhead.comp (ComputableInPolyTime.fst PEnc encBool)
        have htail' := htail.comp (ComputableInPolyTime.fst PEnc encBool)
        have hvals' := hvals.comp (ComputableInPolyTime.fst PEnc encBool)
        have hb := ComputableInPolyTime.snd PEnc encBool
        exact encSearchState_mk_polyTime
          (computableInPolyTime_restrict.comp ((hcur'.prod hhead').prod hb))
          htail' (ComputableInPolyTime.cons' (hhead'.prod hb) hvals')
      have hcond := IsPPTOn.cond hempty hst.isPPTOn hbranch
      refine hcond.congr fun ⟨φ, ⟨cur, vars, vals⟩⟩ => ?_
      cases vars <;> simp [step, bind_pure_comp]
    have hiter : IsPPTOn encCNF encSearchState
        (fun φ => OracleComp.iterate φ.distinctVars.length (step φ) ⟨φ, φ.distinctVars, []⟩) := by
      refine IsPPTOn.iterateWith_of_bounded_growth hcount hinit hstep_ppt
        (growth := fun _ => 10) (.const 10) ?_
      intro φ ⟨cur, vars, vals⟩ next hnext
      cases vars with
      | nil =>
        simp only [step, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
        subst hnext; omega
      | cons v rest =>
        simp only [step, bind_pure_comp, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
        obtain ⟨b, _, rfl⟩ := hnext
        have hcur_le := length_encCNF_restrict_le cur v b
        simp only [encSearchState_apply, encSearchStateFields, length_encPair, encList_cons,
          List.length_append, length_frame, encBool_apply, List.length_singleton]
        omega
    simpa only [searchProg, bind_pure_comp] using
      hiter.map_with computableInPolyTime_eval_lookupAssign
  rw [← ofSet_mem_PromiseRP, mem_PromiseRP_iff_exists_isPPTOn]
  refine ⟨searchProg, hsearch_ppt, ?_, ?_⟩
  · intro φ hφ
    let Good : SearchState → Prop := fun st =>
      st.cur.Satisfiable ∧ st.vars.Nodup ∧ (st.vals.map Prod.fst).Nodup ∧
      (∀ u ∈ st.cur.vars, u ∈ st.vars) ∧ (∀ p ∈ st.vals, p.1 ∉ st.vars) ∧
      ∀ σ : ℕ → Bool, (∀ p ∈ st.vals, σ p.1 = p.2) → st.cur.eval σ = φ.eval σ
    have hstep_good : ∀ st, Good st →
        ((ProbComp.eval (step φ st)).toOuterMeasure {st' | ¬ Good st'}).toReal ≤
          (1 / 2 : ℝ) ^ ((encCNF φ).length + 2) := by
      intro ⟨cur, vars, vals⟩ ⟨hsat, hnodup, hvals_nd, hcov, hdisj, heval⟩
      cases vars with
      | nil =>
        simp only [step, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
        have hg : Good ⟨cur, [], vals⟩ := ⟨hsat, hnodup, hvals_nd, hcov, hdisj, heval⟩
        simp [hg]
      | cons v rest =>
        simp only [step, bind_pure_comp, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
        refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans
          (hMamp_err ((encCNF φ).length + 2) (cur.restrict v true))
        intro b hb
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hb ⊢
        intro heq
        apply hb
        rw [heq]
        have hnodup' : rest.Nodup := (List.nodup_cons.mp hnodup).2
        have hv_notin : v ∉ rest := (List.nodup_cons.mp hnodup).1
        have hv_notin_vals : v ∉ vals.map Prod.fst := by
          intro hm
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          exact hdisj p hp (List.mem_cons_self ..)
        have hsat' : (cur.restrict v (decide (cur.restrict v true ∈ SAT))).Satisfiable := by
          by_cases ht : cur.restrict v true ∈ SAT
          · simp only [ht, decide_true]; exact ht
          · simp only [ht, decide_false]
            obtain ⟨τ, hτ⟩ := hsat
            rcases htv : τ v with _ | _
            · exact ⟨τ, by rwa [CNF.eval_restrict_of_eq htv]⟩
            · exact absurd ⟨τ, by rwa [CNF.eval_restrict_of_eq htv]⟩ ht
        refine ⟨hsat', hnodup', List.nodup_cons.mpr ⟨hv_notin_vals, hvals_nd⟩,
          fun u hu => ?_, fun p hp => ?_, fun σ hσ => ?_⟩
        · have huv : u ≠ v := fun h => CNF.notMem_vars_restrict cur v _ (h ▸ hu)
          have hmem : u ∈ v :: rest := hcov u (List.mem_toFinset.mp
            (Finset.mem_of_mem_erase (CNF.vars_restrict_subset (List.mem_toFinset.mpr hu))))
          exact (List.mem_cons.mp hmem).resolve_left huv
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hv_notin
          · exact fun h => hdisj p hp' (List.mem_cons_of_mem v h)
        · rw [CNF.eval_restrict_of_eq (hσ (v, _) (List.mem_cons_self ..))]
          exact heval σ fun p hp => hσ p (List.mem_cons_of_mem _ hp)
    have hfail_iter : ∀ n (st : SearchState), Good st →
        ((ProbComp.eval (OracleComp.iterate n (step φ) st)).toOuterMeasure
          {st' | ¬ Good st'}).toReal ≤ n * (1 / 2 : ℝ) ^ ((encCNF φ).length + 2) := by
      intro n
      induction n with
      | zero =>
        intro st hst
        simp only [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
          Nat.cast_zero, zero_mul]
        simp [hst]
      | succ n ih =>
        intro st hst
        rw [OracleComp.iterate_succ, ProbComp.eval_bind]
        have h1 := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (p := ProbComp.eval (OracleComp.iterate n (step φ) st))
          (kernel := fun s => ProbComp.eval (step φ s))
          (pre := {s | Good s}) (failure := {s | ¬ Good s})
          (error := (1 / 2 : ℝ) ^ ((encCNF φ).length + 2))
          (by positivity) (fun s _ hs => hstep_good s hs)
        have hih := ih st hst
        have hcomp : ({s | Good s}ᶜ : Set SearchState) = {s | ¬ Good s} := rfl
        rw [hcomp] at h1
        push_cast
        linarith
    have hgood0 : Good ⟨φ, φ.distinctVars, []⟩ := by
      refine ⟨hφ, CNF.nodup_distinctVars φ, List.nodup_nil, fun u hu => ?_,
        (fun _ h => by cases h), fun _ _ => rfl⟩
      exact (CNF.mem_distinctVars).mpr hu
    have hvars_nil : ∀ n st, st.vars.length = n →
        ∀ st' ∈ (ProbComp.eval (OracleComp.iterate n (step φ) st)).support, st'.vars = [] := by
      intro n
      induction n with
      | zero =>
        intro st hlen st' hst'
        simp only [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst'
        subst hst'
        exact List.eq_nil_of_length_eq_zero hlen
      | succ n ih =>
        intro ⟨cur, vars, vals⟩ hlen st' hst'
        rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst'
        obtain ⟨mid, hmid, hst'⟩ := hst'
        cases vars with
        | nil => simp at hlen
        | cons v rest =>
          simp only [step, bind_pure_comp, ProbComp.eval_map, PMF.mem_support_map_iff] at hmid
          obtain ⟨b, _, rfl⟩ := hmid
          exact ih _ (by simpa using hlen) st' hst'
    have hfail := hfail_iter φ.distinctVars.length ⟨φ, φ.distinctVars, []⟩ hgood0
    have hlen_le : φ.distinctVars.length ≤ (encCNF φ).length := by
      calc φ.distinctVars.length ≤ φ.vars.length := by
            rw [CNF.length_distinctVars]
            exact List.toFinset_card_le _
        _ ≤ (encCNF φ).length := SAT.length_vars_le φ
    have hbound : (φ.distinctVars.length : ℝ) * (1 / 2 : ℝ) ^ ((encCNF φ).length + 2) ≤ 1 / 2 := by
      set N := (encCNF φ).length
      have hN : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hle : (φ.distinctVars.length : ℝ) ≤ N := by exact_mod_cast hlen_le
      calc (φ.distinctVars.length : ℝ) * (1 / 2 : ℝ) ^ (N + 2)
          ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (N + 2) := by gcongr
        _ ≤ (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ N * (1 / 4)) := by
            rw [pow_add]; norm_num; gcongr
        _ = 1 / 4 := by rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ 1 / 2 := by norm_num
    have hlookup_nodup : ∀ (l : List (ℕ × Bool)), (l.map Prod.fst).Nodup →
        ∀ p ∈ l, lookupAssign l p.1 = p.2 := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd p hp
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [lookupAssign_cons]
        rcases List.mem_cons.mp hp with rfl | hptl
        · simp
        · have hne : hd.1 ≠ p.1 := fun heq => hnot (List.mem_map.mpr ⟨p, hptl, heq.symm⟩)
          simp [hne, ih hnd' p hptl]
    have hgood_eval : ∀ st', Good st' → st'.vars = [] → φ.eval (lookupAssign st'.vals) = true := by
      intro ⟨cur, vars, vals⟩ ⟨⟨τ, hτ⟩, _, hvals_nd, hcov, _, heval⟩ hnil
      subst hnil
      have hcur_eq : cur.eval (lookupAssign vals) = cur.eval τ :=
        CNF.eval_congr fun u hu => absurd (hcov u hu) (by simp)
      rw [← heval (lookupAssign vals) (hlookup_nodup vals hvals_nd), hcur_eq, hτ]
    set μ := ProbComp.eval
      (OracleComp.iterate φ.distinctVars.length (step φ) ⟨φ, φ.distinctVars, []⟩)
    have hμ_supp : ∀ st ∈ μ.support, st.vars = [] :=
      hvars_nil φ.distinctVars.length ⟨φ, φ.distinctVars, []⟩ rfl
    have hprob_true :
        ((ProbComp.eval (searchProg φ)) true).toReal =
          (μ.toOuterMeasure {st | φ.eval (lookupAssign st.vals) = true}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      simp only [searchProg, bind_pure_comp, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
      rfl
    change 1 / 2 ≤ ((ProbComp.eval (searchProg φ)) true).toReal
    rw [hprob_true]
    have hcompl := PMF.toOuterMeasure_toReal_add_compl μ {st | φ.eval (lookupAssign st.vals) = true}
    have hbad_le : (μ.toOuterMeasure {st | φ.eval (lookupAssign st.vals) = true}ᶜ).toReal ≤
        (μ.toOuterMeasure {st | ¬ Good st}).toReal := by
      have h1 : μ.toOuterMeasure {st | φ.eval (lookupAssign st.vals) = true}ᶜ ≤
          μ.toOuterMeasure {st | ¬ Good st} := by
        rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_le_tsum fun st => ?_
        by_cases hs : st ∈ μ.support
        · by_cases hg : Good st
          · have hev := hgood_eval st hg (hμ_supp st hs)
            simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, hev,
              not_true_eq_false, ↓reduceIte, mul_zero, zero_le]
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hg, not_false_eq_true, ↓reduceIte]
            split_ifs <;> simp
        · rw [PMF.mem_support_iff, not_not] at hs
          simp only [hs, zero_mul, le_rfl]
      exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top μ _) h1
    linarith
  · intro φ hφ hmem
    simp only [searchProg, bind_pure_comp, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨st, _, heval⟩ := hmem
    exact hφ ⟨lookupAssign st.vals, heval⟩

/-- **`SAT ∈ BPP` implies `NP = RP`** (for every type and encoding). -/
theorem NP_eq_RP_of_SAT_mem_BPP (hBPP : SAT ∈ BPP encCNF) :
    ∀ {α : Type} (enc : α ↪ List Bool), NP enc = RP enc := by
  have hSAT_RP : SAT ∈ RP encCNF := SAT_mem_RP_of_SAT_mem_BPP hBPP
  intro α enc
  refine Set.Subset.antisymm (fun L hL => ?_) (RP_subset_NP (enc := enc))
  exact (CookLevin.SAT_npHard enc L hL).mem_RP hSAT_RP

/-- **`#SAT ∈ FPRAS` implies `NP = RP`** (for every type and encoding). -/
theorem NP_eq_RP_of_SharpSAT_mem_FPRAS (hFPRAS : SharpSAT ∈ FPRAS encCNF) :
    ∀ {α : Type} (enc : α ↪ List Bool), NP enc = RP enc := by
  refine NP_eq_RP_of_SAT_mem_BPP ?_
  obtain ⟨A, hAPPT, hAapprox⟩ := hFPRAS
  rw [← ofSet_mem_PromiseBPP, mem_PromiseBPP_iff_exists_isPPTOn]
  let decider : CNF ℕ → ProbComp Bool := fun φ => (fun p => decide (0 < p.1)) <$> A φ 2 2
  have hdec_ppt : IsPPTOn encCNF encBool decider := by
    have hprep : ComputableInPolyTime (fun φ : CNF ℕ => (φ, (2, 2)))
        encCNF (encPair encCNF (encPair encUnary encUnary)) :=
      ComputableInPolyTime.id'.prod ((ComputableInPolyTime.const 2).prod (.const 2))
    exact (hAPPT.preprocess hprep).map
      (ComputableInPolyTime.binary_pos.comp (ComputableInPolyTime.fst encNat encNat))
  refine ⟨decider, hdec_ppt, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · have hA := hAapprox φ 2 2 (by omega)
    have hsub : {out : ℕ × ℕ | ApproxWithin (SharpSAT φ) 2 out.1 out.2} ⊆
        (fun p : ℕ × ℕ => decide (0 < p.1)) ⁻¹' {true} := by
      rintro ⟨num, den⟩ ⟨hden, hle⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      have hc : 0 < SharpSAT φ := SharpSAT.mem_SAT_iff.mp hφ
      have hcR : (0 : ℝ) < SharpSAT φ := by exact_mod_cast hc
      have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
      rw [abs_le] at hle
      have hnum : (0 : ℝ) < (num : ℝ) / den := by
        have : (SharpSAT φ : ℝ) / 2 ≤ (num : ℝ) / den := by linarith [hle.1]
        linarith
      have : (0 : ℝ) < num := (div_pos_iff_of_pos_right hdenR).mp hnum
      exact_mod_cast this
    have hprob : (3 / 4 : ℝ) ≤ ((ProbComp.eval (decider φ)).toOuterMeasure {true}).toReal := by
      rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
      calc (3 / 4 : ℝ) = 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := hA.trans (PMF.toOuterMeasure_toReal_mono _ hsub)
    rw [PMF.toOuterMeasure_apply_singleton] at hprob
    change 2 / 3 ≤ ((ProbComp.eval (decider φ)) true).toReal
    linarith
  · have hA := hAapprox φ 2 2 (by omega)
    have hc0 : SharpSAT φ = 0 := by
      by_contra hne
      exact hφ (SharpSAT.mem_SAT_iff.mpr (Nat.pos_of_ne_zero hne))
    have hsub : {out : ℕ × ℕ | ApproxWithin (SharpSAT φ) 2 out.1 out.2} ⊆
        (fun p : ℕ × ℕ => !decide (0 < p.1)) ⁻¹' {true} := by
      rintro ⟨num, den⟩ hnd
      rw [hc0] at hnd
      have h0 : num = 0 := ApproxWithin.num_eq_zero hnd
      simp [h0]
    have hprob : (3 / 4 : ℝ) ≤
        ((ProbComp.eval (Bool.not <$> decider φ)).toOuterMeasure {true}).toReal := by
      rw [Functor.map_map, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
      calc (3 / 4 : ℝ) = 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := hA.trans (PMF.toOuterMeasure_toReal_mono _ hsub)
    rw [PMF.toOuterMeasure_apply_singleton] at hprob
    change 2 / 3 ≤ ((ProbComp.eval (Bool.not <$> decider φ)) true).toReal
    linarith

end Papers.arxiv_1001_4987
