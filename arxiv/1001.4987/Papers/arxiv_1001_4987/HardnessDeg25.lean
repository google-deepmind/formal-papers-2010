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
public import Papers.arxiv_1001_4987.ComplexityClassification
public import CslibFrontier.Computability.Complexity.Classes.FPRAS
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
import Papers.arxiv_1001_4987.Relations
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import Papers.arxiv_1001_4987.BISBlowup
import Papers.arxiv_1001_4987.ComplexityCollapse
import Papers.arxiv_1001_4987.ExpanderMatchings
import Papers.arxiv_1001_4987.Deg6GapIS
import Papers.arxiv_1001_4987.Deg6GapISAnalysis
import Papers.arxiv_1001_4987.DFJ25Blowup
import Papers.arxiv_1001_4987.DFJ25Expectation
import Papers.arxiv_1001_4987.HypergraphReductions
import Papers.arxiv_1001_4987.PropFifteen
import Papers.arxiv_1001_4987.Trichotomy
import Papers.arxiv_1001_4987.UnboundedComplexity
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inapproximability of degree-25 `#IS` and Corollary 17

This module combines the degree-6 randomized gap-IS reduction (`Deg6GapIS`, `Deg6GapISAnalysis`)
and the degree-25 bipartite blowup (`DFJ25Blowup`, `DFJ25Expectation`) to prove unconditionally
under standard Lean axioms:

* `numISd_25_not_mem_FPRAS`: `#IS_25 ∈ FPRAS → NP = RP` (Dyer–Frieze–Jerrum 2002).
* `numISd_25_le_AP_numWHISd`: `#IS_25 ≤_AP #w-HIS_d` for all `w ≥ 2`, `d ≥ 25`.
* `numWHISd_not_mem_FPRAS`: `#w-HIS_d ∈ FPRAS → NP = RP` for all `w ≥ 2`, `d ≥ 25`.
* `cor_main` (**Corollary 17**, `cor:main`, `dyer.tex:1003-1020`): for every finite Boolean
  constraint language `Γ` and every `d ≥ 25`, `#CSP_d(Γ ∪ Γ_pin)` is in `FP` if `Γ` is affine,
  AP-equivalent to `#BIS` if `Γ ⊆ IM-conj` is non-affine, and has no FPRAS unless `NP = RP`
  otherwise.

It also records unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the
headline theorems of the paper.

## Main results

* `Papers.arxiv_1001_4987.numISd_25_not_mem_FPRAS`
* `Papers.arxiv_1001_4987.numISd_25_le_AP_numWHISd`
* `Papers.arxiv_1001_4987.numWHISd_not_mem_FPRAS`
* `Papers.arxiv_1001_4987.cor_main` (Corollary 17)
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Probability Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Dyer–Frieze–Jerrum inapproximability of `#IS_25` -/

/-- Finite Markov inequality on `Fin n → Bool` for a nonneg real-valued function `f`. -/
private theorem markov_fin_bool {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ w, 0 ≤ f w) {T : ℝ} (hT : 0 < T) :
    ((Finset.univ.filter fun w : Fin n → Bool => T < f w).card : ℝ) / (2 : ℝ) ^ n ≤
      ((∑ w : Fin n → Bool, f w) / (2 : ℝ) ^ n) / T := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum : T * ((Finset.univ.filter fun w : Fin n → Bool => T < f w).card : ℝ) ≤
      ∑ w : Fin n → Bool, f w := by
    calc T * ((Finset.univ.filter fun w : Fin n → Bool => T < f w).card : ℝ)
        = ∑ _w ∈ Finset.univ.filter fun w : Fin n → Bool => T < f w, T := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Finset.univ.filter fun w : Fin n → Bool => T < f w, f w :=
            Finset.sum_le_sum fun w hw => le_of_lt (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : Fin n → Bool, f w :=
            Finset.sum_le_univ_sum_of_nonneg hf
  rw [le_div_iff₀ hT, div_mul_eq_mul_div, mul_comm _ T]
  exact div_le_div_of_nonneg_right hsum h2.le

/-- Parameterized proof of Dyer–Frieze–Jerrum (2002) keeping `K = 12000` and `E = 2387700`
abstract so unary constant encodings do not unfold large numerals during typechecking. -/
private theorem numISd_25_not_mem_FPRAS_aux {K E : ℕ} (hK : K = 12000) (hE : E = 2387700)
    (hFPRAS : numISd 25 ∈ FPRAS encGraph) :
    ∀ {α : Type} (enc : α ↪ List Bool), NP enc = RP enc := by
  classical
  obtain ⟨A, hAPPT, hAapprox⟩ := hFPRAS
  obtain ⟨N0, hN0_ge, hN0_exp⟩ := exists_N0_bad_matchings_le
  -- Construct a PPT decider for `GapMaxExactThreeSAT (199/200) (176/200)` with constant `K =
  -- 12000`.
  have hK1 : 1 ≤ K := by omega
  let sampleG0 (φ : CNF ℕ) : ProbComp Graph :=
    (fun w => deg6Graph N0 φ w) <$> BitString.sampleList (deg6SeedLen N0 φ)
  let sampleG25 (G0 : Graph) : ProbComp Graph :=
    (fun w => dfj25Graph K G0 w) <$> BitString.sampleList (dfj25SeedLen K G0)
  let runG25 (φ : CNF ℕ) : ProbComp Graph := do
    let G0 ← sampleG0 φ
    sampleG25 G0
  let runEst (φ : CNF ℕ) : ProbComp (ℕ × ℕ) := do
    let G25 ← runG25 φ
    A G25 2 4
  let checkEst (φ : CNF ℕ) (est : ℕ × ℕ) : Bool :=
    decide (2 ^ (E * (repMult N0 φ * φ.length)) * est.2 ≤ 2 * est.1)
  let decider (φ : CNF ℕ) : ProbComp Bool :=
    checkEst φ <$> runEst φ
  -- Prove `IsPPTOn encCNF encBool decider`.
  have hG0_ppt : IsPPTOn encCNF encGraph sampleG0 :=
    IsPPTOn.of_seeded (computableInPolyTime_deg6SeedLen N0) (computableInPolyTime_deg6Graph N0)
  have hG25_ppt : IsPPTOn encGraph encGraph sampleG25 := by
    have hlen : ComputableInPolyTime (fun G0 : Graph => dfj25SeedLen K G0)
        encGraph encUnary := by
      have h := computableInPolyTime_dfj25SeedLen.comp'
        ((ComputableInPolyTime.const (encIn := encGraph) (encOut := encUnary) K).prod
          (ComputableInPolyTime.id' (encIn := encGraph)))
      exact h
    have hfun : ComputableInPolyTime
        (fun p : Graph × List Bool => dfj25Graph K p.1 p.2)
        (encPair encGraph encBits) encGraph := by
      have h := computableInPolyTime_dfj25Graph.comp'
        (((ComputableInPolyTime.const (encIn := encPair encGraph encBits)
            (encOut := encUnary) K).prod
          (ComputableInPolyTime.fst encGraph encBits)).prod
          (ComputableInPolyTime.snd encGraph encBits))
      exact h
    exact IsPPTOn.of_seeded hlen hfun
  have hrunG25_ppt : IsPPTOn encCNF encGraph runG25 :=
    IsPPTOn.bind_with hG0_ppt (hG25_ppt.preprocess (ComputableInPolyTime.snd encCNF encGraph))
  have hA24_ppt : IsPPTOn encGraph (encPair encNat encNat) (fun G => A G 2 4) :=
    hAPPT.preprocess (ComputableInPolyTime.id'.prod
      ((ComputableInPolyTime.const 2).prod (.const 4)))
  have hrunEst_ppt : IsPPTOn encCNF (encPair encNat encNat) runEst :=
    IsPPTOn.bind_with hrunG25_ppt
      (hA24_ppt.preprocess (ComputableInPolyTime.snd encCNF encGraph))
  have hcheck_poly : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) => checkEst p.1 p.2)
      (encPair encCNF (encPair encNat encNat)) encBool := by
    let encIn := encPair encCNF (encPair encNat encNat)
    have hφlen : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.1.length) encIn encUnary :=
      CNF.computableInPolyTime_length (ComputableInPolyTime.fst encCNF (encPair encNat encNat))
    have hrep : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => repMult N0 p.1) encIn encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const N0)
          (ComputableInPolyTime.unary_mul' (.const 10) hφlen)) (.const 1)
    have hexp : ComputableInPolyTime
        (fun p : CNF ℕ × (ℕ × ℕ) => E * (repMult N0 p.1 * p.1.length)) encIn encUnary :=
      ComputableInPolyTime.unary_mul' (.const E)
        (ComputableInPolyTime.unary_mul' hrep hφlen)
    have hpow : ComputableInPolyTime
        (fun p : CNF ℕ × (ℕ × ℕ) => 2 ^ (E * (repMult N0 p.1 * p.1.length)))
        encIn encNat :=
      computableInPolyTime_pow2.comp hexp
    have hnum : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.2.1) encIn encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd encCNF (encPair encNat encNat))
    have hden : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.2.2) encIn encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd encCNF (encPair encNat encNat))
    exact ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_mul' hpow hden)
      (ComputableInPolyTime.binary_mul' (.const 2) hnum)
  have hdec_ppt : IsPPTOn encCNF encBool decider :=
    IsPPTOn.map_with hrunEst_ppt hcheck_poly
  -- Show `GapMaxExactThreeSAT (199/200) (176/200) ∈ PromiseBPP encCNF`.
  have hGap_BPP : GapMaxExactThreeSAT (199 / 200 : ℝ) (176 / 200 : ℝ) ∈ PromiseBPP encCNF := by
    rw [mem_PromiseBPP_iff_exists_isPPTOn]
    refine ⟨decider, hdec_ppt, fun φ hφyes => ?_, fun φ hφno => ?_⟩
    · -- YES-instance: `199/200 ≤ 1 - φ.unsatVal`.
      obtain ⟨hφ, hyes⟩ := mem_yes_GapMaxExactThreeSAT.mp hφyes
      set m' := repMult N0 φ * φ.length
      set T := 2 ^ (E * m')
      -- Every `G25` in the support of `runG25 φ` has max degree `≤ 25` and `T ≤ numIS G25`.
      have hG25_good : ∀ G25 ∈ (ProbComp.eval (runG25 φ)).support,
          GraphHasMaxDegree 25 G25 ∧ T ≤ numIS G25 := by
        intro G25 hsup
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsup
        obtain ⟨G0, hG0sup, hG25sup⟩ := hsup
        rw [ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff] at hG0sup
        obtain ⟨w0, _, rfl⟩ := hG0sup
        rw [ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff] at hG25sup
        obtain ⟨w1, _, rfl⟩ := hG25sup
        obtain ⟨hnd0, hlen0, hdeg6⟩ := deg6Graph_spec N0 φ hφ w0
        have hdeg25 : GraphHasMaxDegree 25 (dfj25Graph K (deg6Graph N0 φ w0) w1) :=
          dfj25Graph_maxDegree hK1 hnd0 hdeg6 w1
        obtain ⟨I, hIsub, hIind, hIcard⟩ := deg6Graph_yes_indep N0 hφ hyes w0
        have hlow := dfj25Graph_yes_lower hK1 hnd0 hIsub hIind w1
        have hexp_le : E * m' ≤
            (9 * (deg6Graph N0 φ w0).vertices.length + I.card) * K := by
          rw [hlen0, hK, hE]; dsimp only [m']; omega
        exact ⟨hdeg25, (Nat.pow_le_pow_right (by norm_num) hexp_le).trans hlow⟩
      have hstep_yes : ∀ G25 ∈ (ProbComp.eval (runG25 φ)).support,
          G25 ∈ (Set.univ : Set Graph) →
            (15 / 16 : ℝ) ≤
              ((ProbComp.eval (checkEst φ <$> A G25 2 4)).toOuterMeasure {true}).toReal := by
        intro G25 hsup _
        obtain ⟨hdeg25, hTle⟩ := hG25_good G25 hsup
        have hA := hAapprox G25 2 4 (by omega)
        have hsub : {out : ℕ × ℕ | ApproxWithin (numISd 25 G25) 2 out.1 out.2} ⊆
            checkEst φ ⁻¹' {true} := by
          rintro ⟨num, den⟩ ⟨hden, hle⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, checkEst, decide_eq_true_eq]
          rw [numISd_of_valid hdeg25] at hle
          rw [abs_le] at hle
          have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
          have hTR : (T : ℝ) ≤ (numIS G25 : ℝ) := by exact_mod_cast hTle
          have hhalf : (T : ℝ) / 2 ≤ (num : ℝ) / den := by linarith [hle.1]
          have hmul : (T : ℝ) * den ≤ 2 * (num : ℝ) := by
            have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenR).mp hhalf
            linarith
          exact_mod_cast hmul
        rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
        calc (15 / 16 : ℝ) = 1 - (1 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ _ := hA.trans (PMF.toOuterMeasure_toReal_mono _ hsub)
      have hprob : (1 : ℝ) * (15 / 16 : ℝ) ≤
          ((ProbComp.eval (decider φ)).toOuterMeasure {true}).toReal := by
        have hbind_eq : ProbComp.eval (decider φ) =
            (ProbComp.eval (runG25 φ)).bind (fun G25 => ProbComp.eval (checkEst φ <$> A G25 2 4))
              := by
          simp only [decider, runEst, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
        rw [hbind_eq]
        exact PMF.toOuterMeasure_bind_ge_mul _ _ Set.univ {true} (by norm_num)
          (by
            rw [((ProbComp.eval (runG25 φ)).toOuterMeasure_apply_eq_one_iff Set.univ).mpr
              (Set.subset_univ _), ENNReal.toReal_one])
          hstep_yes
      rw [PMF.toOuterMeasure_apply_singleton] at hprob
      change 2 / 3 ≤ ((ProbComp.eval (decider φ)) true).toReal
      linarith
    · -- NO-instance: `1 - φ.unsatVal ≤ 176/200`.
      obtain ⟨hφ, hno⟩ := (mem_no_GapMaxExactThreeSAT (by norm_num)).mp hφno
      have hφ_ne : 1 ≤ φ.length := by
        by_contra h0
        have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        simp only [CNF.unsatVal] at hno
        norm_num at hno
      set m' := repMult N0 φ * φ.length
      have hm'_pos : 1 ≤ m' := Nat.mul_pos (one_le_repMult N0 φ) hφ_ne
      set T := 2 ^ (E * m')
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      -- Step 1: `G0` fails `GoodG0` with probability `≤ 1 / 20`.
      let GoodG0 : Set Graph :=
        {G0 | G0.vertices.Nodup ∧ G0.vertices.length = 21 * m' ∧ GraphHasMaxDegree 6 G0 ∧
          GraphIndepCardBound G0 (1976 * m')}
      have hbad_G0 : ((ProbComp.eval (sampleG0 φ)).toOuterMeasure GoodG0ᶜ).toReal ≤ 1 / 20 := by
        rw [ProbComp.eval_map, BitString.eval_sampleList,
          BitString.toOuterMeasure_map_uniformList_toReal]
        refine le_trans ?_ (deg6Graph_no_bad_prob_le hN0_ge hN0_exp hφ hφ_ne hno)
        gcongr with r
        intro hr hb
        obtain ⟨hnd0, hlen0, hdeg6⟩ := deg6Graph_spec N0 φ hφ (List.ofFn r)
        exact hr ⟨hnd0, hlen0, hdeg6, hb⟩
      -- Step 2: Given `G0 ∈ GoodG0`, `G25` fails `GoodG25` (`deg ≤ 25 ∧ numIS ≤ T / 20`) w.p. `≤
      -- 1/10`.
      let GoodG25 : Set Graph :=
        {G25 | GraphHasMaxDegree 25 G25 ∧ (numIS G25 : ℝ) ≤ (T : ℝ) / 20}
      have hbad_G25 : ∀ G0 ∈ (ProbComp.eval (sampleG0 φ)).support, G0 ∈ GoodG0 →
          ((ProbComp.eval (sampleG25 G0)).toOuterMeasure GoodG25ᶜ).toReal ≤ 1 / 10 := by
        intro G0 _ ⟨hnd0, hlen0, hdeg6, hbound0⟩
        rw [ProbComp.eval_map, BitString.eval_sampleList,
          BitString.toOuterMeasure_map_uniformList_toReal]
        set α := (1976 * m') / 200
        have hα : ∀ S : Finset ℕ, S ⊆ G0.vertices.toFinset →
            G0.toSimpleGraph.IsIndepSet (S : Set ℕ) → S.card ≤ α := fun S hS hI => by
          have h := (graphIndepCardBound_iff G0 (1976 * m')).mp hbound0 S hS hI
          dsimp only [α]; omega
        have hexp := dfj25Graph_expected_numIS_le hK1 hnd0 hα
        -- Bound `E[numIS G25] ≤ T / 200`.
        have hexp_le : (∑ w : Fin (dfj25SeedLen K G0) → Bool,
              (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ)) /
              (2 : ℝ) ^ (dfj25SeedLen K G0) ≤
            (T : ℝ) / 200 := by
          refine hexp.trans ?_
          rw [hlen0]
          have hαR : (α : ℝ) ≤ (1976 / 200 : ℝ) * (m' : ℝ) := by
            have h1 : 200 * α ≤ 1976 * m' := Nat.mul_div_le (1976 * m') 200
            have h1R : (200 : ℝ) * (α : ℝ) ≤ (1976 : ℝ) * (m' : ℝ) := by exact_mod_cast h1
            linarith
          have hexp_arg : ((9 + 1 / 400 : ℝ) * ((21 * m' : ℕ) : ℝ) + (α : ℝ)) *
              (K : ℝ) * Real.log 2 ≤ ((2387190 * m' : ℕ) : ℝ) * Real.log 2 := by
            have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have hcoeff : ((9 + 1 / 400 : ℝ) * ((21 * m' : ℕ) : ℝ) + (α : ℝ)) *
                (K : ℝ) ≤ ((2387190 * m' : ℕ) : ℝ) := by
              rw [hK]; push_cast; norm_num; linarith
            exact mul_le_mul_of_nonneg_right hcoeff hlog2
          have hexp_pow : Real.exp (((9 + 1 / 400 : ℝ) * ((21 * m' : ℕ) : ℝ) + (α : ℝ)) *
              (K : ℝ) * Real.log 2) ≤ (2 : ℝ) ^ (2387190 * m') := by
            calc Real.exp (((9 + 1 / 400 : ℝ) * ((21 * m' : ℕ) : ℝ) + (α : ℝ)) *
                    (K : ℝ) * Real.log 2)
                ≤ Real.exp (((2387190 * m' : ℕ) : ℝ) * Real.log 2) :=
                  Real.exp_le_exp.mpr hexp_arg
              _ = (2 : ℝ) ^ (2387190 * m') := by
                  rw [← Real.log_pow, Real.exp_log (by positivity)]
          have hbase_le : ((10 * K + 1 : ℕ) : ℝ) ^ (21 * m') ≤
              (2 : ℝ) ^ (357 * m') := by
            have h17 : ((10 * K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 17 := by
              rw [hK]; norm_num
            calc ((10 * K + 1 : ℕ) : ℝ) ^ (21 * m')
                ≤ ((2 : ℝ) ^ 17) ^ (21 * m') := pow_le_pow_left₀ (by positivity) h17 _
              _ = (2 : ℝ) ^ (357 * m') := by rw [← pow_mul]; congr 1; ring
          have hgap : (800 : ℝ) ≤ (2 : ℝ) ^ (153 * m') := by
            calc (800 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
              _ ≤ (2 : ℝ) ^ (153 * m') := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 10 ≤
                    153 * m')
          have hTsplit : (T : ℝ) = (2 : ℝ) ^ (357 * m') * (2 : ℝ) ^ (2387190 * m') *
              (2 : ℝ) ^ (153 * m') := by
            dsimp only [T]; rw [hE]; push_cast
            rw [← pow_add, ← pow_add]; congr 1; ring
          calc 4 * ((10 * K + 1 : ℕ) : ℝ) ^ (21 * m') *
                Real.exp (((9 + 1 / 400 : ℝ) * ((21 * m' : ℕ) : ℝ) + (α : ℝ)) *
                  (K : ℝ) * Real.log 2)
              ≤ 4 * (2 : ℝ) ^ (357 * m') * (2 : ℝ) ^ (2387190 * m') := by gcongr
            _ ≤ (2 : ℝ) ^ (357 * m') * (2 : ℝ) ^ (2387190 * m') * ((2 : ℝ) ^ (153 * m') / 200) := by
                have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (357 * m') * (2 : ℝ) ^ (2387190 * m') := by
                  positivity
                nlinarith
            _ = (T : ℝ) / 200 := by rw [hTsplit]; ring
        have hmarkov := markov_fin_bool
          (fun w : Fin (dfj25SeedLen K G0) → Bool =>
            (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ))
          (fun _ => by positivity) (show (0 : ℝ) < (T : ℝ) / 20 by positivity)
        have hmarkov_le :
            ((Finset.univ.filter fun w : Fin (dfj25SeedLen K G0) → Bool =>
                (T : ℝ) / 20 <
                  (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ)).card : ℝ) /
              (2 : ℝ) ^ (dfj25SeedLen K G0) ≤ 1 / 10 := by
          refine hmarkov.trans ?_
          calc ((∑ w : Fin (dfj25SeedLen K G0) → Bool,
                (numIS (dfj25Graph K G0 (List.ofFn w)) : ℝ)) /
                (2 : ℝ) ^ (dfj25SeedLen K G0)) / ((T : ℝ) / 20)
              ≤ ((T : ℝ) / 200) / ((T : ℝ) / 20) := by gcongr
            _ = 1 / 10 := by field_simp [hT_pos.ne']; norm_num
        refine le_trans ?_ hmarkov_le
        gcongr with r
        intro hr
        simp only [Set.mem_compl_iff, GoodG25, Set.mem_ofPred_eq, not_and, not_le] at hr
        exact hr (dfj25Graph_maxDegree hK1 hnd0 hdeg6 (List.ofFn r))
      -- Combine steps 1 and 2: `P[G25 ∉ GoodG25] ≤ 1/20 + 1/10 = 3/20`.
      have hbad_runG25 : ((ProbComp.eval (runG25 φ)).toOuterMeasure GoodG25ᶜ).toReal ≤ 3 / 20 := by
        rw [ProbComp.eval_bind]
        have h := PMF.toOuterMeasure_bind_failure_toReal_le
          (ProbComp.eval (sampleG0 φ)) (fun G0 => ProbComp.eval (sampleG25 G0))
          GoodG0 GoodG25ᶜ (by norm_num : (0 : ℝ) ≤ 1 / 10) hbad_G25
        linarith
      -- Step 3: Given `G25 ∈ GoodG25`, `A G25 2 4` causes acceptance with probability `≤ 1/16`.
      have hbad_est : ∀ G25 ∈ (ProbComp.eval (runG25 φ)).support, G25 ∈ GoodG25 →
          ((ProbComp.eval (checkEst φ <$> A G25 2 4)).toOuterMeasure {true}).toReal ≤ 1 / 16 := by
        intro G25 _ ⟨hdeg25, hZle⟩
        have hA := hAapprox G25 2 4 (by omega)
        have hsub : {out : ℕ × ℕ | ApproxWithin (numISd 25 G25) 2 out.1 out.2} ⊆
            (checkEst φ ⁻¹' {true})ᶜ := by
          rintro ⟨num, den⟩ ⟨hden, hle⟩ hacc
          simp only [Set.mem_preimage, Set.mem_singleton_iff, checkEst, decide_eq_true_eq] at hacc
          rw [numISd_of_valid hdeg25] at hle
          rw [abs_le] at hle
          have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
          have haccR : (T : ℝ) * den ≤ 2 * (num : ℝ) := by exact_mod_cast hacc
          have hrat : (T : ℝ) / 2 ≤ (num : ℝ) / den :=
            (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenR).mpr (by linarith)
          have hup : (num : ℝ) / den ≤ (3 / 2 : ℝ) * (numIS G25 : ℝ) := by linarith [hle.2]
          linarith
        rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
        have hcompl := PMF.toOuterMeasure_toReal_mono (ProbComp.eval (A G25 2 4)) hsub
        have hadd := PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval (A G25 2 4))
          (checkEst φ ⁻¹' {true})
        have h1516 : (15 / 16 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 4 := by norm_num
        linarith
      -- Total NO-instance acceptance probability `≤ 3/20 + 1/16 = 17/80 < 1/3`!
      have hacc_le : ((ProbComp.eval (decider φ)).toOuterMeasure {true}).toReal ≤ 17 / 80 := by
        have hbind_eq : ProbComp.eval (decider φ) =
            (ProbComp.eval (runG25 φ)).bind (fun G25 => ProbComp.eval (checkEst φ <$> A G25 2 4))
              := by
          simp only [decider, runEst, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
        rw [hbind_eq]
        have h := PMF.toOuterMeasure_bind_failure_toReal_le
          (ProbComp.eval (runG25 φ)) (fun G25 => ProbComp.eval (checkEst φ <$> A G25 2 4))
          GoodG25 {true} (by norm_num : (0 : ℝ) ≤ 1 / 16) hbad_est
        linarith
      -- Therefore rejection probability `((ProbComp.eval (Bool.not <$> decider φ)) true).toReal ≥
      -- 2/3`.
      have hrej : (63 / 80 : ℝ) ≤
          ((ProbComp.eval (Bool.not <$> decider φ)).toOuterMeasure {true}).toReal := by
        have heq_set : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by
          ext b; cases b <;> simp
        have hadd := PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval (decider φ)) {true}
        rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply, heq_set]
        linarith
      rw [PMF.toOuterMeasure_apply_singleton] at hrej
      change 2 / 3 ≤ ((ProbComp.eval (Bool.not <$> decider φ)) true).toReal
      linarith
  -- Transfer via Håstad's NP-hardness of `GapMaxExactThreeSAT (199/200) (176/200)` to `SAT ∈ BPP`.
  have hHard : PromiseProblem.NPHard encCNF
      (GapMaxExactThreeSAT (199 / 200 : ℝ) (176 / 200 : ℝ)) := by
    have h := GapMaxExactThreeSAT_npHard (δ := (1 / 200 : ℝ)) (ε := (1 / 200 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    convert h using 2 <;> norm_num
  have hRed : PromiseProblem.PolyTimeReducible encCNF encCNF (PromiseProblem.ofSet SAT)
      (GapMaxExactThreeSAT (199 / 200 : ℝ) (176 / 200 : ℝ)) :=
    (PromiseProblem.npHard_iff_hardUnder.mp hHard) encCNF SAT SAT.mem_NP
  have hSAT_BPP : SAT ∈ BPP encCNF :=
    (ofSet_mem_PromiseBPP (enc := encCNF) (A := SAT)).mp (hRed.mem_PromiseBPP hGap_BPP)
  exact fun {α} enc => NP_eq_RP_of_SAT_mem_BPP hSAT_BPP enc

/-- **Dyer–Frieze–Jerrum (2002)**: if `#IS_25 ∈ FPRAS`, then `NP = RP` for every type and
encoding. -/
theorem numISd_25_not_mem_FPRAS (hFPRAS : numISd 25 ∈ FPRAS encGraph) :
    ∀ {α : Type} (enc : α ↪ List Bool), NP enc = RP enc :=
  numISd_25_not_mem_FPRAS_aux rfl rfl hFPRAS

/-! ### Reduction `#IS_25 ≤_AP #w-HIS_d` and inapproximability of `#w-HIS_d` (`w ≥ 2, d ≥ 25`) -/

private theorem hasPolyBitLength_numISd (d : ℕ) : HasPolyBitLength encGraph (numISd d) := by
  classical
  refine ⟨fun G => G.vertices.length + 1,
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length encNat).comp (encGraph_vertices_polyTime .id')) (.const 1),
    fun G => ?_⟩
  rw [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have hle : numISd d G ≤ 2 ^ G.vertices.length := by
    by_cases h : GraphHasMaxDegree d G
    · rw [numISd_of_valid h, numIS_eq_card]
      calc (G.vertices.toFinset.powerset.filter fun S : Finset ℕ =>
              G.toSimpleGraph.IsIndepSet (S : Set ℕ)).card
          ≤ G.vertices.toFinset.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ G.vertices.toFinset.card := Finset.card_powerset _
        _ ≤ 2 ^ G.vertices.length :=
            Nat.pow_le_pow_right (by norm_num) (List.toFinset_card_le G.vertices)
    · rw [numISd_of_not_valid h]; exact Nat.zero_le _
  have hlt : 2 ^ G.vertices.length < 2 ^ (G.vertices.length + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos G.vertices.length; omega
  exact lt_of_le_of_lt hle hlt

/-- For `w ≥ 2` and `d ≥ 25`, `#IS_25 ≤_AP #w-HIS_d` via exact polynomial-time reduction. -/
theorem numISd_25_le_AP_numWHISd {w d : ℕ} (hw : 2 ≤ w) (hd : 25 ≤ d) :
    APReducible encGraph encHypergraph (numISd 25) (numWHISd w d) := by
  classical
  let dedupV (G : Graph) : List ℕ := G.vertices.eraseDupsBy fun a b => decide (a = b)
  let cleanG (G : Graph) : Graph := ⟨dedupV G, G.edges⟩
  let degOk (G : Graph) : Bool :=
    (dedupV G).all fun u => decide (((dedupV G).filter fun v => graphAdjBool G u v).length ≤ 25)
  let badH : HypergraphInstance := ⟨0, [[]]⟩
  let red (G : Graph) : HypergraphInstance :=
    if degOk G then
      ⟨(dedupV G).length, (simpleEdgePairs (cleanG G)).map fun e => [e.1, e.2]⟩
    else badH
  have hbad : ¬ badH.Valid w d := fun h => by
    have h0 := h.1 [] List.mem_cons_self; simp at h0
  -- Characterize `dedupV G`: same elements as `G.vertices` and `Nodup`.
  have hdedup_mem : ∀ G v, v ∈ dedupV G ↔ v ∈ G.vertices := fun G _ => List.mem_eraseDupsBy_eq
  have hdedup_nodup : ∀ G, (dedupV G).Nodup := fun G => List.nodup_eraseDupsBy_eq G.vertices
  -- `degOk G = true ↔ GraphHasMaxDegree 25 G`.
  have hdegOk_iff : ∀ G, degOk G = true ↔ GraphHasMaxDegree 25 G := by
    intro G
    simp only [degOk, List.all_eq_true, decide_eq_true_eq, graphHasMaxDegree_iff]
    have hcard_eq : ∀ u (hu : u ∈ G.vertices),
        ((dedupV G).filter fun v => graphAdjBool G u v).length =
          (Finset.univ.filter fun z : {x // x ∈ G.vertices} =>
            G.induced.Adj ⟨u, hu⟩ z).card := by
      intro u hu
      have hnd_f : ((dedupV G).filter fun v => graphAdjBool G u v).Nodup :=
        (hdedup_nodup G).filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      refine Finset.card_bij (fun v hv =>
          ⟨v, (hdedup_mem G v).mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩)
        (fun v hv => ?_) (fun v₁ _ v₂ _ h => congrArg Subtype.val h) (fun z hz => ?_)
      · have hfilt := List.mem_filter.mp (List.mem_toFinset.mp hv)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.induced_adj,
          Graph.toSimpleGraph_adj]
        exact graphAdjBool_eq_true.mp hfilt.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.induced_adj,
          Graph.toSimpleGraph_adj] at hz
        refine ⟨z.1, ?_, Subtype.ext rfl⟩
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨(hdedup_mem G z.1).mpr z.2, graphAdjBool_eq_true.mpr hz⟩
    constructor
    · intro h ⟨u, hu⟩
      rw [← hcard_eq u hu]
      exact h u ((hdedup_mem G u).mpr hu)
    · intro h u hu
      have hu' := (hdedup_mem G u).mp hu
      rw [hcard_eq u hu']
      exact h ⟨u, hu'⟩
  -- Polynomial-time computability of `red`.
  have hred_poly : ComputableInPolyTime red encGraph encHypergraph := by
    have hV : ComputableInPolyTime (fun G : Graph => G.vertices) encGraph (encList encNat) :=
      encGraph_vertices_polyTime .id'
    have hE : ComputableInPolyTime (fun G : Graph => G.edges)
        encGraph (encList (encPair encNat encNat)) :=
      encGraph_edges_polyTime .id'
    have hdedup : ComputableInPolyTime dedupV encGraph (encList encNat) :=
      ComputableInPolyTime.eraseDupsByWithInput hV
        (ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.snd encGraph encNat).comp
            (ComputableInPolyTime.fst (encPair encGraph encNat) encNat))
          (ComputableInPolyTime.snd (encPair encGraph encNat) encNat))
    have hclean : ComputableInPolyTime cleanG encGraph encGraph :=
      encGraph_mk_polyTime hdedup hE
    have hdeg_poly : ComputableInPolyTime degOk encGraph encBool := by
      let enc1 := encPair encGraph encNat
      let enc2 := encPair enc1 encNat
      have hG2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) enc2 encGraph :=
        (ComputableInPolyTime.fst encGraph encNat).comp (ComputableInPolyTime.fst enc1 encNat)
      have hu2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) enc2 encNat :=
        (ComputableInPolyTime.snd encGraph encNat).comp (ComputableInPolyTime.fst enc1 encNat)
      have hv2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) enc2 encNat :=
        ComputableInPolyTime.snd enc1 encNat
      have hadj : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => graphAdjBool q.1.1 q.1.2 q.2) enc2 encBool := by
        have hE2 := encGraph_edges_polyTime hG2
        have hne := ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_eq' hu2 hv2)
        have hm1 := ComputableInPolyTime.decide_mem hE2 (hu2.prod hv2)
        have hm2 := ComputableInPolyTime.decide_mem hE2 (hv2.prod hu2)
        exact hne.bool_and' (hm1.bool_or' hm2)
      have hfilt : ComputableInPolyTime
          (fun p : Graph × ℕ => (dedupV p.1).filter fun v => graphAdjBool p.1 p.2 v)
          enc1 (encList encNat) :=
        ComputableInPolyTime.filterWithInput (hdedup.comp (ComputableInPolyTime.fst _ _)) hadj
      have hle25 : ComputableInPolyTime
          (fun p : Graph × ℕ => decide (((dedupV p.1).filter fun v =>
            graphAdjBool p.1 p.2 v).length ≤ 25)) enc1 encBool :=
        ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length encNat).comp hfilt) (.const 25)
      exact ComputableInPolyTime.allWithInput hdedup hle25
    have hnv : ComputableInPolyTime (fun G : Graph => (dedupV G).length) encGraph encUnary :=
      (ComputableInPolyTime.length encNat).comp hdedup
    have hpairs : ComputableInPolyTime (fun G : Graph => simpleEdgePairs (cleanG G))
        encGraph (encList (encPair encUnary encUnary)) :=
      computableInPolyTime_simpleEdgePairs.comp hclean
    have hedges : ComputableInPolyTime
        (fun G : Graph => (simpleEdgePairs (cleanG G)).map fun e => [e.1, e.2])
        encGraph (encList (encList encNat)) := by
      have hcell : ComputableInPolyTime (fun e : ℕ × ℕ => [e.1, e.2])
          (encPair encUnary encUnary) (encList encNat) :=
        ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
            (.const []))
      exact (ComputableInPolyTime.map hcell).comp hpairs
    exact hdeg_poly.ite' (encHypergraph_mk_polyTime hnv hedges) (.const badH)
  -- Exact preservation of independent-set count.
  refine APReducible.of_exact_mul red (fun _ => 1) hred_poly (.const 1) (fun _ => le_rfl)
    (fun G => ?_) (hasPolyBitLength_numISd 25)
  simp only [red, one_mul]
  by_cases hdeg : GraphHasMaxDegree 25 G
  · have hok : degOk G = true := (hdegOk_iff G).mpr hdeg
    simp only [hok, ↓reduceIte, numISd_of_valid hdeg]
    set V := dedupV G
    set G' := cleanG G
    set E := simpleEdgePairs G'
    set H : HypergraphInstance := ⟨V.length, E.map fun e => [e.1, e.2]⟩
    have hVnd : V.Nodup := hdedup_nodup G
    have hHvalid : H.Valid w d := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, hj, hlt, _⟩ := mem_simpleEdgePairs_iff.mp hij
        refine ⟨by simp, by simpa using hw, ?_, fun v hv => ?_⟩
        · simp [Nat.ne_of_lt hlt]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> assumption
      · rw [List.map_map, List.nodup_map_iff_inj_on (nodup_simpleEdgePairs G')]
        intro e₁ h1 e₂ h2 heq
        obtain ⟨_, _, hlt1, _⟩ := mem_simpleEdgePairs_iff.mp h1
        obtain ⟨_, _, hlt2, _⟩ := mem_simpleEdgePairs_iff.mp h2
        simp only [Function.comp_apply] at heq
        have h11 : e₁.1 ∈ [e₂.1, e₂.2].toFinset := by rw [← heq]; simp
        have h12 : e₁.2 ∈ [e₂.1, e₂.2].toFinset := by rw [← heq]; simp
        have h21 : e₂.1 ∈ [e₁.1, e₁.2].toFinset := by rw [heq]; simp
        have h22 : e₂.2 ∈ [e₁.1, e₁.2].toFinset := by rw [heq]; simp
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
          at h11 h12 h21 h22
        exact Prod.ext (by omega) (by omega)
      · intro v
        by_cases hv : v < V.length
        · have hv_mem : V[v] ∈ G.vertices := (hdedup_mem G V[v]).mp (List.getElem_mem hv)
          have hdeg_v := hdeg ⟨V[v], hv_mem⟩
          rw [List.countP_eq_length_filter]
          have hnd_e : (H.edges.filter fun e => decide (v ∈ e)).Nodup := by
            have hHnd : H.edges.Nodup :=
              (nodup_simpleEdgePairs G').map fun a b h => by
                simp only [List.cons.injEq, and_true] at h; exact Prod.ext h.1 h.2
            exact hHnd.filter _
          rw [← List.toFinset_card_of_nodup hnd_e]
          let otherV (e : List ℕ) : {x // x ∈ G.vertices} :=
            if h : e.length = 2 ∧ e.getD 0 0 < V.length ∧ e.getD 1 0 < V.length then
              if e.getD 0 0 =
                v then ⟨V[e.getD 1 0]'h.2.2, (hdedup_mem G _).mp (List.getElem_mem h.2.2)⟩
              else ⟨V[e.getD 0 0]'h.2.1, (hdedup_mem G _).mp (List.getElem_mem h.2.1)⟩
            else ⟨V[v], hv_mem⟩
          have hle25 : (H.edges.filter fun e => decide (v ∈ e)).toFinset.card ≤
              (Finset.univ.filter fun z : {x // x ∈ G.vertices} =>
                G.induced.Adj ⟨V[v], hv_mem⟩ z).card := by
            refine Finset.card_le_card_of_injOn otherV (fun e he => ?_) (fun e₁ h1 e₂ h2 heq => ?_)
            · have hf := List.mem_filter.mp (List.mem_toFinset.mp he)
              obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hf.1
              obtain ⟨hi, hj, hlt, hadj⟩ := mem_simpleEdgePairs_iff.mp hij
              have hmemv : v = i ∨ v = j := by simpa using hf.2
              have hcond : ([i, j].length = 2 ∧ [i, j].getD 0 0 < V.length ∧
                  [i, j].getD 1 0 < V.length) := ⟨rfl, hi, hj⟩
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [otherV]
              simp only [hcond]
              simp only [List.getD_cons_zero, List.getD_cons_succ]
              change G.toSimpleGraph.Adj V[v] _
              rcases hmemv with rfl | rfl
              · simp only [↓reduceIte]; exact hadj
              · simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hadj.symm
            · have hf1 := List.mem_filter.mp (List.mem_toFinset.mp h1)
              have hf2 := List.mem_filter.mp (List.mem_toFinset.mp h2)
              obtain ⟨⟨i₁, j₁⟩, hij1, rfl⟩ := List.mem_map.mp hf1.1
              obtain ⟨⟨i₂, j₂⟩, hij2, rfl⟩ := List.mem_map.mp hf2.1
              obtain ⟨hi1, hj1, hlt1, _⟩ := mem_simpleEdgePairs_iff.mp hij1
              obtain ⟨hi2, hj2, hlt2, _⟩ := mem_simpleEdgePairs_iff.mp hij2
              have hm1 : v = i₁ ∨ v = j₁ := by simpa using hf1.2
              have hm2 : v = i₂ ∨ v = j₂ := by simpa using hf2.2
              have hcond1 : ([i₁, j₁].length = 2 ∧ [i₁, j₁].getD 0 0 < V.length ∧
                  [i₁, j₁].getD 1 0 < V.length) := ⟨rfl, hi1, hj1⟩
              have hcond2 : ([i₂, j₂].length = 2 ∧ [i₂, j₂].getD 0 0 < V.length ∧
                  [i₂, j₂].getD 1 0 < V.length) := ⟨rfl, hi2, hj2⟩
              have hval := congrArg Subtype.val heq
              dsimp only [otherV] at hval
              simp only [hcond1, hcond2] at hval
              simp only [List.getD_cons_zero, List.getD_cons_succ] at hval
              rcases hm1 with rfl | rfl <;> rcases hm2 with h2v | h2v
              · subst h2v
                simp only [↓reduceIte] at hval
                have hj := (List.Nodup.getElem_inj_iff hVnd).mp hval
                rw [hj]
              · subst h2v
                simp only [↓reduceIte, Nat.ne_of_lt hlt2] at hval
                have := (List.Nodup.getElem_inj_iff hVnd).mp hval; omega
              · subst h2v
                simp only [↓reduceIte, Nat.ne_of_lt hlt1] at hval
                have := (List.Nodup.getElem_inj_iff hVnd).mp hval; omega
              · subst h2v
                simp only [Nat.ne_of_lt hlt1, Nat.ne_of_lt hlt2, ↓reduceIte] at hval
                have hi := (List.Nodup.getElem_inj_iff hVnd).mp hval
                rw [hi]
          exact (hle25.trans hdeg_v).trans hd
        · have h0 : H.edges.countP (fun e => decide (v ∈ e)) = 0 := by
            rw [List.countP_eq_zero]; intro e he
            obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp he
            obtain ⟨hi, hj, _, _⟩ := mem_simpleEdgePairs_iff.mp hij
            change i < V.length at hi; change j < V.length at hj
            simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]; omega
          omega
    rw [numWHISd_of_valid hHvalid, numIS_eq_card]
    refine (Finset.card_bij (fun S _ => (Finset.range V.length).filter fun i => V.getD i 0 ∈ S)
      (fun S hS => ?_) (fun S₁ h1 S₂ h2 heq => ?_) (fun T hT => ?_)).symm
    · obtain ⟨hSsub, hSind⟩ := Finset.mem_filter.mp hS
      have hSsub' := Finset.mem_powerset.mp hSsub
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.filter_subset _ _, fun e he hsub => ?_⟩
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp he
      obtain ⟨hi, hj, _, hadj⟩ := mem_simpleEdgePairs_iff.mp hij
      have hiT : i ∈ (Finset.range V.length).filter fun k => V.getD k 0 ∈ S :=
        hsub (by simp)
      have hjT : j ∈ (Finset.range V.length).filter fun k => V.getD k 0 ∈ S :=
        hsub (by simp)
      have hVi : V[i] ∈ S := by
        have := (Finset.mem_filter.mp hiT).2
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
      have hVj : V[j] ∈ S := by
        have := (Finset.mem_filter.mp hjT).2
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
      exact hSind hVi hVj hadj.ne hadj
    · have hS1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have hS2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      ext x
      by_cases hx : x ∈ G.vertices
      · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem ((hdedup_mem G x).mpr hx)
        change i < V.length at hi
        change V[i]'hi = x at hxi
        have hmem := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_range, hi, true_and,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hxi] at hmem
        exact hmem
      · have h1x : x ∉ S₁ := fun h => hx (List.mem_toFinset.mp (hS1 h))
        have h2x : x ∉ S₂ := fun h => hx (List.mem_toFinset.mp (hS2 h))
        simp [h1x, h2x]
    · obtain ⟨hTsub, _, hTind⟩ := Finset.mem_filter.mp hT
      have hTsub' := Finset.mem_powerset.mp hTsub
      let S : Finset ℕ := T.image fun i => V.getD i 0
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩, ?_⟩
      · obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
        have hi := Finset.mem_range.mp (hTsub' hiT)
        rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact (hdedup_mem G _).mp (List.getElem_mem hi)
      · intro a ha b hb hne hadj
        obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hb
        have hi := Finset.mem_range.mp (hTsub' hiT)
        have hj := Finset.mem_range.mp (hTsub' hjT)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hne hadj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hne hadj
        have hij_ne : i ≠ j := fun h => hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · have hmemE : (i, j) ∈ E := mem_simpleEdgePairs_iff.mpr ⟨hi, hj, hlt, hadj⟩
          refine hTind [i, j] (List.mem_map.mpr ⟨(i, j), hmemE, rfl⟩) fun z hz => ?_
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> assumption
        · have hmemE : (j, i) ∈ E := mem_simpleEdgePairs_iff.mpr ⟨hj, hi, hgt, hadj.symm⟩
          refine hTind [j, i] (List.mem_map.mpr ⟨(j, i), hmemE, rfl⟩) fun z hz => ?_
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> assumption
      · ext i
        simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_image]
        constructor
        · rintro ⟨hi, j, hjT, hjeq⟩
          have hj := Finset.mem_range.mp (hTsub' hjT)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hjeq
          have : j = i := (List.Nodup.getElem_inj_iff hVnd).mp hjeq
          rwa [← this]
        · intro hiT
          exact ⟨Finset.mem_range.mp (hTsub' hiT), i, hiT, rfl⟩
  · have hok : degOk G = false := Bool.eq_false_iff.mpr fun h => hdeg ((hdegOk_iff G).mp h)
    simp only [hok, Bool.false_eq_true, ↓reduceIte, numISd_of_not_valid hdeg,
      numWHISd_of_not_valid hbad]

/-- For `w ≥ 2` and `d ≥ 25`, `#w-HIS_d` has no FPRAS unless `NP = RP`. -/
theorem numWHISd_not_mem_FPRAS {w d : ℕ} (hw : 2 ≤ w) (hd : 25 ≤ d)
    (hFPRAS : numWHISd w d ∈ FPRAS encHypergraph) :
    ∀ {α : Type} (enc : α ↪ List Bool), NP enc = RP enc :=
  numISd_25_not_mem_FPRAS
    (APReducible.mem_FPRAS hypergraphDecoder (numISd_25_le_AP_numWHISd hw hd) hFPRAS)

/-! ### Width lower bound for non-affine `OR-conj`/`NAND-conj` relations and Corollary 17 -/

private theorem two_le_relWidth_of_not_isAffine {r : ℕ} {R : BoolRel r}
    (hNotAff : ¬ IsAffine R) (hON : IsORConj R ∨ IsNANDConj R) : 2 ≤ relWidth R := by
  have hne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hNotAff ⟨[⟨[], true⟩], fun a => by simp [hemp, AffineSystem.Holds, AffineEquation.Holds]⟩
  rcases relWidth_eq_zero_or_two_le' hne hON with hw0 | hw2
  · exfalso; apply hNotAff
    have hAffinePins : ∀ (P0 P1 : Finset (Fin r)),
        (∀ a : Fin r → Bool, a ∈ R ↔ (∀ i ∈ P0, a i = false) ∧ ∀ i ∈ P1, a i = true) →
        IsAffine R := by
      intro P0 P1 hdef
      refine ⟨(P0.toList.map fun i => ⟨[i], false⟩) ++ (P1.toList.map fun i => ⟨[i], true⟩),
        fun a => ?_⟩
      rw [hdef a]
      simp only [AffineSystem.Holds, List.mem_append, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨h0, h1⟩ eq heq
        rcases heq with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · simp [AffineEquation.Holds, h0 i hi]
        · simp [AffineEquation.Holds, h1 i hi]
      · intro hall
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := hall ⟨[i], false⟩ (Or.inl ⟨i, hi, rfl⟩)
          simp only [AffineEquation.Holds, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero] at h
          cases hai : a i <;> simp [hai] at h ⊢
        · have h := hall ⟨[i], true⟩ (Or.inr ⟨i, hi, rfl⟩)
          simp only [AffineEquation.Holds, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero] at h
          cases hai : a i <;> simp [hai] at h ⊢
    rcases hON with hOR | hNAND
    · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
      rw [relWidth_eq_of_normalized_OR hne hnorm hdef] at hw0
      have hemp_cl : φ.clauses = ∅ := by
        by_contra hne_cl
        obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hne_cl
        have h2 := (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)
        rw [ORConjFormula.width_eq_sup] at hw0; omega
      exact hAffinePins φ.pins0 φ.pins1 fun a => by
        rw [hdef a]; simp [ORConjFormula.evalOR_iff, hemp_cl]
    · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_NAND hne hNAND
      rw [relWidth_eq_of_normalized_NAND hne hnorm hdef] at hw0
      have hemp_cl : φ.clauses = ∅ := by
        by_contra hne_cl
        obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hne_cl
        have h2 := (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)
        rw [ORConjFormula.width_eq_sup] at hw0; omega
      exact hAffinePins φ.pins0 φ.pins1 fun a => by
        rw [hdef a]; simp [ORConjFormula.evalNAND_iff, hemp_cl]
  · exact hw2

/-- **Corollary 17** (`cor:main`, `dyer.tex:1003-1020`): let `Γ` be a finite Boolean constraint
language and `d ≥ 25`:
* If every `R ∈ Γ` is affine, then `#CSP_d(Γ ∪ Γ_pin) ∈ FP`.
* Otherwise, if `Γ ⊆ IM-conj`, then `#CSP_d(Γ ∪ Γ_pin) ≡_AP #BIS`.
* Otherwise, there is no FPRAS for `#CSP_d(Γ ∪ Γ_pin)` unless `NP = RP`. -/
theorem cor_main {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    {d : ℕ} (hd : 25 ≤ d) :
    ((∀ r : Rel, IsAffine (langRel arity sem r)) →
      numCSPd d (withPinsArity arity) (withPinsSem sem) ∈
        FP (encDeclaredCSP (encWithPins encRel))) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (∀ r : Rel, IsIMConj (langRel arity sem r)) →
      APEquiv (encDeclaredCSP (encWithPins encRel)) encBipartite
        (numCSPd d (withPinsArity arity) (withPinsSem sem)) numBIS) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (¬ ∀ r : Rel, IsIMConj (langRel arity sem r)) →
      numCSPd d (withPinsArity arity) (withPinsSem sem) ∈
        FPRAS (encDeclaredCSP (encWithPins encRel)) →
      ∀ {α : Type} (enc : α ↪ List Bool), NP enc = RP enc) := by
  classical
  cases nonempty_fintype Rel
  obtain ⟨h1, h2, h3, h4⟩ := theorem_complexity encRel arity sem (by omega : 3 ≤ d)
  refine ⟨h1, h2, fun hNotAff hNotIM hFPRAS α enc => ?_⟩
  have hNotAff' := hNotAff; push Not at hNotAff'
  obtain ⟨r₀, hr₀⟩ := hNotAff'
  let _ : Nonempty Rel := ⟨r₀⟩
  by_cases hON : (∀ r : Rel, IsORConj (langRel arity sem r)) ∨
      (∀ r : Rel, IsNANDConj (langRel arity sem r))
  · have hred := (h3 hNotAff hNotIM hON).1
    have hw2 : 2 ≤ langMaxWidth arity sem :=
      (two_le_relWidth_of_not_isAffine hr₀ (hON.imp (fun h => h r₀) (fun h => h r₀))).trans
        (relWidth_le_langMaxWidth arity sem r₀)
    have hHIS_FPRAS : numWHISd (langMaxWidth arity sem) d ∈ FPRAS encHypergraph :=
      APReducible.mem_FPRAS (declaredCSPDecoder (withPinsDecoder (decoderOfFintype encRel)))
        hred hFPRAS
    exact numWHISd_not_mem_FPRAS hw2 hd hHIS_FPRAS enc
  · have hSharpSAT_red :=
      (h4 hNotAff hNotIM (fun h => hON (Or.inl h)) (fun h => hON (Or.inr h))).2
    have hSharpSAT_FPRAS : SharpSAT ∈ FPRAS encCNF :=
      APReducible.mem_FPRAS (declaredCSPDecoder (withPinsDecoder (decoderOfFintype encRel)))
        hSharpSAT_red hFPRAS
    exact NP_eq_RP_of_SharpSAT_mem_FPRAS hSharpSAT_FPRAS enc

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Concrete 1-in-3 Boolean relation `{(1,0,0), (0,1,0), (0,0,1)}`, lying outside `Affine`,
`IM-conj`, `OR-conj`, and `NAND-conj`. -/
def r1in3 : BoolRel 3 :=
  Finset.univ.filter fun a : Fin 3 → Bool =>
    (a 0 && !a 1 && !a 2) || (!a 0 && a 1 && !a 2) || (!a 0 && !a 1 && a 2)

/-- Non-vacuity witness for the main complexity classification (`theorem_complexity` / `cor_main` /
`thrm_unbounded` / `prop_im_bis` / `prop_HIS_to_ORconj` / `prop_ORconj_to_HIS` / `thrm_degree_1`):
each of the four classification regimes (affine, non-affine `IM-conj`, non-affine `OR-conj`, and
outside all three) is simultaneously inhabited by a concrete finite Boolean constraint language. -/
theorem headline_classification_nonvacuous :
    (IsAffine rEq ∧ rEq.Nonempty) ∧
    (IsIMConj rImp ∧ ¬ IsAffine rImp) ∧
    (IsORConj rOr ∧ ¬ IsIMConj rOr ∧ ¬ IsAffine rOr ∧ relWidth rOr = 2) ∧
    (¬ IsAffine r1in3 ∧ ¬ IsIMConj r1in3 ∧ ¬ IsORConj r1in3 ∧ ¬ IsNANDConj r1in3 ∧
      r1in3.Nonempty) := by
  classical
  have h1 : IsAffine rEq ∧ rEq.Nonempty := by
    refine ⟨⟨[⟨[0, 1], false⟩], fun a => ?_⟩, ⟨fun _ => false, by simp [mem_rEq]⟩⟩
    simp only [mem_rEq, AffineSystem.Holds, List.mem_singleton, forall_eq, AffineEquation.Holds,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> decide
  have hAff_xor : ∀ {r : ℕ} {R : BoolRel r}, IsAffine R →
      ∀ a b c : Fin r → Bool, a ∈ R → b ∈ R → c ∈ R →
        (fun i => xor (xor (a i) (b i)) (c i)) ∈ R := by
    intro r R hAff a b c ha hb hc
    rw [isAffine_iff_parity] at hAff
    have hpar := hAff ![a, b, c] (fun j => by fin_cases j <;> assumption)
    convert Finset.mem_coe.mp hpar using 1
    funext i
    have h3 : ∀ x y z : Bool, xor (xor x y) z = Cslib.parity 3 ![x, y, z] := by decide
    rw [h3]
    congr 1; funext j; fin_cases j <;> rfl
  have hIM_and : ∀ {r : ℕ} {R : BoolRel r}, IsIMConj R →
      ∀ a b : Fin r → Bool, a ∈ R → b ∈ R → (fun i => a i && b i) ∈ R := by
    rintro r R (rfl | ⟨P₀, P₁, E, hφ⟩) a b ha hb
    · cases ha
    · rw [hφ] at ha hb ⊢
      obtain ⟨ha0, ha1, haimp⟩ := ha
      obtain ⟨hb0, hb1, hbimp⟩ := hb
      refine ⟨fun i hi => by simp [ha0 i hi, hb0 i hi],
        fun i hi => by simp [ha1 i hi, hb1 i hi], fun e he h1 => ?_⟩
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨haimp e he h1.1, hbimp e he h1.2⟩
  have hOR_or : ∀ {r : ℕ} {R : BoolRel r}, IsORConj R →
      ∀ a b : Fin r → Bool, a ∈ R → b ∈ R → (fun i => a i || b i) ∈ R := by
    rintro r R ⟨φ, hφ⟩ a b ha hb
    rw [hφ] at ha hb ⊢
    obtain ⟨ha0, ha1, hacl⟩ := ha
    obtain ⟨hb0, hb1, hbcl⟩ := hb
    refine ⟨fun i hi => by simp [ha0 i hi, hb0 i hi],
      fun i hi => by simp [ha1 i hi, hb1 i hi], fun S hS => ?_⟩
    obtain ⟨i, hi, hai⟩ := hacl S hS
    exact ⟨i, hi, by simp [hai]⟩
  have hNAND_and : ∀ {r : ℕ} {R : BoolRel r}, IsNANDConj R →
      ∀ a b : Fin r → Bool, a ∈ R → b ∈ R → (fun i => a i && b i) ∈ R := by
    rintro r R ⟨φ, hφ⟩ a b ha hb
    rw [hφ] at ha hb ⊢
    obtain ⟨ha0, ha1, hacl⟩ := ha
    obtain ⟨hb0, hb1, hbcl⟩ := hb
    refine ⟨fun i hi => by simp [ha0 i hi, hb0 i hi],
      fun i hi => by simp [ha1 i hi, hb1 i hi], fun S hS => ?_⟩
    obtain ⟨i, hi, hai⟩ := hacl S hS
    exact ⟨i, hi, by simp [hai]⟩
  have h2 : IsIMConj rImp ∧ ¬ IsAffine rImp := by
    refine ⟨Or.inr ⟨∅, ∅, {(0, 1)}, fun a => ?_⟩, fun hAff => ?_⟩
    · simp only [mem_rImp, Finset.notMem_empty, false_implies, implies_true, Finset.mem_singleton,
        forall_eq, true_and]
    · have h00 : (fun _ : Fin 2 => false) ∈ rImp := by decide
      have h01 : (fun i : Fin 2 => decide (i = 1)) ∈ rImp := by decide
      have h11 : (fun _ : Fin 2 => true) ∈ rImp := by decide
      have hbad := hAff_xor hAff _ _ _ h00 h01 h11
      have hnot : (fun i : Fin 2 =>
          xor (xor false (decide (i = 1))) true) ∉ rImp := by decide
      exact hnot hbad
  have h3 : IsORConj rOr ∧ ¬ IsIMConj rOr ∧ ¬ IsAffine rOr ∧ relWidth rOr = 2 := by
    have hOR : IsORConj rOr := ⟨⟨∅, ∅, {Finset.univ}⟩, fun a => by
      simp only [mem_rOr, ORConjFormula.evalOR_iff, Finset.notMem_empty, false_implies,
        implies_true, Finset.mem_singleton, forall_eq, true_and]
      cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [Fin.exists_fin_two, ha0, ha1]⟩
    have h10 : (fun i : Fin 2 => decide (i = 0)) ∈ rOr := by decide
    have h01 : (fun i : Fin 2 => decide (i = 1)) ∈ rOr := by decide
    have h11 : (fun _ : Fin 2 => true) ∈ rOr := by decide
    have hnIM : ¬ IsIMConj rOr := fun hIM => by
      have hbad := hIM_and hIM _ _ h10 h01
      have hnot : (fun i : Fin 2 => decide (i = 0) && decide (i = 1)) ∉ rOr := by decide
      exact hnot hbad
    have hnAff : ¬ IsAffine rOr := fun hAff => by
      have hbad := hAff_xor hAff _ _ _ h10 h01 h11
      have hnot : (fun i : Fin 2 =>
          xor (xor (decide (i = 0)) (decide (i = 1))) true) ∉ rOr := by decide
      exact hnot hbad
    have hw2 : relWidth rOr = 2 := by
      have hge : 2 ≤ relWidth rOr := two_le_relWidth_of_not_isAffine hnAff (Or.inl hOR)
      have hne : rOr.Nonempty := ⟨_, h10⟩
      obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
      rw [relWidth_eq_of_normalized_OR hne hnorm hdef] at hge ⊢
      have hle : φ.width ≤ 2 := Finset.sup_le fun S _ =>
        (Finset.card_le_univ S).trans (by simp)
      omega
    exact ⟨hOR, hnIM, hnAff, hw2⟩
  have h4 : ¬ IsAffine r1in3 ∧ ¬ IsIMConj r1in3 ∧ ¬ IsORConj r1in3 ∧ ¬ IsNANDConj r1in3 ∧
      r1in3.Nonempty := by
    have he0 : (fun i : Fin 3 => decide (i = 0)) ∈ r1in3 := by decide
    have he1 : (fun i : Fin 3 => decide (i = 1)) ∈ r1in3 := by decide
    have he2 : (fun i : Fin 3 => decide (i = 2)) ∈ r1in3 := by decide
    refine ⟨fun hAff => ?_, fun hIM => ?_, fun hOR => ?_, fun hNAND => ?_, ⟨_, he0⟩⟩
    · have hbad := hAff_xor hAff _ _ _ he0 he1 he2
      have hnot : (fun i : Fin 3 =>
          xor (xor (decide (i = 0)) (decide (i = 1))) (decide (i = 2))) ∉ r1in3 := by decide
      exact hnot hbad
    · have hbad := hIM_and hIM _ _ he0 he1
      have hnot : (fun i : Fin 3 => decide (i = 0) && decide (i = 1)) ∉ r1in3 := by decide
      exact hnot hbad
    · have hbad := hOR_or hOR _ _ he0 he1
      have hnot : (fun i : Fin 3 => decide (i = 0) || decide (i = 1)) ∉ r1in3 := by decide
      exact hnot hbad
    · have hbad := hNAND_and hNAND _ _ he0 he1
      have hnot : (fun i : Fin 3 => decide (i = 0) && decide (i = 1)) ∉ r1in3 := by decide
      exact hnot hbad
  exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_1001_4987
