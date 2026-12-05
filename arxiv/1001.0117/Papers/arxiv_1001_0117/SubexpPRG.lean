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
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.Schedule
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Design
import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand

/-!
# Subexponential-hardness pseudorandom generator (Theorem `\label{lm:pseudorandom}`)

Formalizes **Theorem `\label{lm:pseudorandom}`** (`section2.tex:109-114`, Nisan–Wigderson 1994 /
Impagliazzo–Wigderson 1997 / Sudan–Trevisan–Vadhan 2001): if there exists `A ∈ E` and `ε > 0`
whose De Morgan circuit complexity is eventually at least `2 ^ (m ^ ε)`, then there exists `k > 0`
and a PRG family `G` with seed length `m(n) = (⌊log₂(n + 2)⌋ + 1) ^ k` running in time
`2 ^ O(m(n))` that `(1 / n)`-fools every size-`n` De Morgan circuit for all sufficiently large `n`.

## Proof overview

1. **Explicit prime search & Reed–Solomon polynomial design**:
   For `λ = ⌊log₂(n + 2)⌋ + 1`, `b = 200 * λ`, `M = (40 * b) ^ e` (`1 / e ≤ ε`), and
   `N = 4 * (M + 1) * b`, find the least prime `p ≥ N` (`p ≤ 2 * N` by Bertrand's postulate) and
   extract blocks via the graphs of degree-`≤ λ` polynomials over `ZMod p` evaluated in a single
   linear unary loop (`evalRS`), matching `Cslib.rsDesign p N (λ + 1)` embedded into
   `Fin (m n)` by `(x, y) ↦ x * p + y`.
2. **STV worst-case-to-average-case amplification**:
   By `Cslib.HardnessEncoding.isAverageCaseHard_encodedSlice_of`, the encoded slice
   `encodedSlice A_lang M N` is average-case hard for circuit size `2 ^ (4 * λ)`.
3. **Nisan–Wigderson fooling & `2 ^ O(m(n))` computability**:
   Apply `Cslib.Crypto.PRG.NisanWigderson.abs_card_div_sub_card_div_lt` for `(1 / n)`-fooling and
   `ComputableInPolyTime.exists_computableInO_pad` with padding `P = 2 ^ |s|` for the runtime bound.

## Main results

* `theorem_pseudorandom`: Theorem `\label{lm:pseudorandom}` (`section2.tex:109-114`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.HardnessEncoding
open Cslib.BinaryField Cslib.AffineDisperser Cslib.Crypto.PRG.NisanWigderson
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Filter

/-! ### Explicit prime search and Reed–Solomon block extraction -/

private def isPrimeBool (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range m).all fun d => decide (d < 2) || decide (m % d ≠ 0)

private lemma isPrimeBool_eq_true_iff (m : ℕ) : isPrimeBool m = true ↔ m.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d hdm hdvd => ?_⟩
    rcases hall d hdm with hlt | hne
    · have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl
      · simp at hdvd; omega
      · rfl
    · exact (hne (Nat.mod_eq_zero_of_dvd hdvd)).elim
  · rintro ⟨h2, hprime⟩
    refine ⟨h2, fun d hdm => ?_⟩
    by_cases hlt : d < 2
    · exact Or.inl hlt
    · right
      intro hmod
      have := hprime d hdm (Nat.dvd_of_mod_eq_zero hmod)
      omega

private def leastPrimeGe (N : ℕ) : ℕ :=
  ((List.range (2 * max N 2 + 1)).filter fun m => decide (N ≤ m) && isPrimeBool m).getD 0 2

private lemma leastPrimeGe_spec (N : ℕ) :
    (leastPrimeGe N).Prime ∧ N ≤ leastPrimeGe N ∧ leastPrimeGe N ≤ 2 * max N 2 := by
  let M := max N 2
  have hM0 : M ≠ 0 := by dsimp [M]; omega
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M hM0
  set L := (List.range (2 * max N 2 + 1)).filter fun m => decide (N ≤ m) && isPrimeBool m
  have hp_mem : p ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      isPrimeBool_eq_true_iff]
    refine ⟨by omega, by omega, hp⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hp_mem
  cases hL : L with
  | nil => exact (hne hL).elim
  | cons q rest =>
    have hq_mem : q ∈ L := hL ▸ List.mem_cons_self
    simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      isPrimeBool_eq_true_iff] at hq_mem
    have hval : leastPrimeGe N = q := by simp [leastPrimeGe, L, hL]
    rw [hval]
    exact ⟨hq_mem.2.2, hq_mem.2.1, by omega⟩

private lemma computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  unfold isPrimeBool
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2) || decide (p.1 % p.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 % p.2 ≠ 0))
        (encPair encUnary encUnary) encBool := by
      have hm : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 % p.2 = 0))
          (encPair encUnary encUnary) encBool := by fun_prop
      have heq : (fun p : ℕ × ℕ => decide (p.1 % p.2 ≠ 0)) =
          fun p => if decide (p.1 % p.2 = 0) then false else true := by
        funext p; by_cases h : p.1 % p.2 = 0 <;> simp [h]
      rw [heq]
      exact ite_decide hm (const false) (const true)
    fun_prop
  have hall : ComputableInPolyTime
      (fun m : ℕ => (List.range m).all fun d => decide (d < 2) || decide (m % d ≠ 0))
      encUnary encBool := by
    have hmap := mapWithInput (encIn := encUnary) (encA := encUnary) (encB := encBool)
      (list := List.range) (f := fun m d => decide (d < 2) || decide (m % d ≠ 0))
      (unary_range' id') hstep
    have hfold : ComputableInPolyTime (fun l : List Bool => l.foldl (· && ·) true)
        (encList encBool) encBool := by
      refine foldlWith_of_bounded_growth (encP := encBool) (encA := encBool)
        (encL := encList encBool) (encB := encBool)
        (par := fun _ => false) (list := id) (init := fun _ => true)
        (step := fun _ a b => a && b) (const false) id' (const true) (by fun_prop)
        (growth := fun _ => 1) (PolyBounded.const 1) fun _ _ _ _ => by simp
    have hall_eq (m : ℕ) :
        ((List.range m).all fun d => decide (d < 2) || decide (m % d ≠ 0)) =
        ((List.range m).map fun d => decide (d < 2) || decide (m % d ≠ 0)).foldl (· && ·) true := by
      have hgen (p : ℕ → Bool) (l : List ℕ) :
          ∀ b : Bool, l.foldl (fun acc d => acc && p d) b = (b && l.all p) := by
        induction l with
        | nil => intro b; simp
        | cons a t ih =>
          intro b
          rw [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
      simpa [List.foldl_map] using (hgen (fun d => decide (d < 2) || decide (m % d ≠ 0))
        (List.range m) true).symm
    simpa only [Function.comp_def, hall_eq] using hfold.comp hmap
  fun_prop

private lemma computableInPolyTime_leastPrimeGe :
    ComputableInPolyTime leastPrimeGe encUnary encUnary := by
  unfold leastPrimeGe
  have hmax : ComputableInPolyTime (fun N : ℕ => 2 * max N 2 + 1) encUnary encUnary := by
    have hm : ComputableInPolyTime (fun N : ℕ => max N 2) encUnary encUnary := by
      simpa only [Nat.max_def] using
        ite_decide (unary_le' id' (const 2)) (const 2) id'
    fun_prop
  have hpred : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 ≤ q.2) && isPrimeBool q.2)
      (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 ≤ q.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => isPrimeBool q.2)
        (encPair encUnary encUnary) encBool :=
      computableInPolyTime_isPrimeBool.comp (snd encUnary encUnary)
    fun_prop
  have hfilt := filterWithInput (test := fun N m => decide (N ≤ m) && isPrimeBool m)
    (unary_range' hmax) hpred
  exact listGetDWithInput hfilt (const 0) 2

/-- One Horner/power step for evaluating the degree-`< k` polynomial indexed by `i` at `x`
modulo `p`. State is `(q, xpow, acc)`. -/
private def rsEvalStep (par : ℕ × ℕ) (st : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  let p := par.1
  let x := par.2
  if p = 0 then ((0, 0), 0)
  else ((st.1.1 / p, (st.1.2 * x) % p), (st.2 + (st.1.1 % p) * st.1.2) % p)

/-- Evaluate the `i`-th base-`p` polynomial of degree `< k` at `x` modulo `p`. -/
private def rsEval (p x k i : ℕ) : ℕ :=
  ((rsEvalStep (p, x))^[k] ((i, 1 % p), 0)).2

private lemma rsEvalStep_iterate_spec (p x i : ℕ) (hp : 0 < p) :
    ∀ r : ℕ,
      let st := (rsEvalStep (p, x))^[r] ((i, 1 % p), 0)
      st.1.1 = i / p ^ r ∧
      st.1.2 = x ^ r % p ∧
      st.2 < p ∧
      (st.2 : ZMod p) = ∑ j : Fin r, (((i / p ^ j.val) % p : ℕ) : ZMod p) * (x : ZMod p) ^ j.val
  | 0 => by simp [hp]
  | r + 1 => by
    obtain ⟨hq, hxp, hacc_lt, hacc⟩ := rsEvalStep_iterate_spec p x i hp r
    rw [Function.iterate_succ_apply']
    set st := (rsEvalStep (p, x))^[r] ((i, 1 % p), 0)
    have hp0 : p ≠ 0 := hp.ne'
    refine ⟨?_, ?_, by simp only [rsEvalStep, hp0, ↓reduceIte]; exact Nat.mod_lt _ hp, ?_⟩
    · simp only [rsEvalStep, hp0, ↓reduceIte, hq, Nat.div_div_eq_div_mul, ← pow_succ]
    · simp only [rsEvalStep, hp0, ↓reduceIte, hxp, pow_succ, Nat.mod_mul_mod]
    · simp only [rsEvalStep, hp0, ↓reduceIte, hq, hxp, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last]
      rw [← hacc, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod (x ^ r) p,
        Nat.cast_pow]

/-- Base-`p` coefficient vector `Fin k → ZMod p` of `i : ℕ`. -/
private def baseCoeff (p k i : ℕ) : Fin k → ZMod p :=
  fun r => (((i / p ^ r.val) % p : ℕ) : ZMod p)

private lemma baseCoeff_val_sum (p : ℕ) (hp : 0 < p) :
    ∀ (k i : ℕ), i < p ^ k →
      (∑ r : Fin k, ((i / p ^ r.val) % p) * p ^ r.val) = i
  | 0, i, hi => by simp at hi; simp [hi]
  | k + 1, i, hi => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv_lt : i / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]; exact hi
    have ih := baseCoeff_val_sum p hp k (i / p) hdiv_lt
    have hshift :
        (∑ r : Fin k, ((i / p ^ (r.val + 1)) % p) * p ^ (r.val + 1)) =
          p * ∑ r : Fin k, (((i / p) / p ^ r.val) % p) * p ^ r.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm p (p ^ r.val)]
      ring
    rw [hshift, ih]
    exact Nat.mod_add_div i p

private lemma baseCoeff_injOn {p k : ℕ} (hp : 0 < p) :
    Set.InjOn (baseCoeff p k) {i : ℕ | i < p ^ k} := by
  intro i hi j hj hij
  have h1 := baseCoeff_val_sum p hp k i hi
  have h2 := baseCoeff_val_sum p hp k j hj
  rw [← h1, ← h2]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hEq : (baseCoeff p k i r).val = (baseCoeff p k j r).val := congrArg ZMod.val (congrFun hij r)
  have : NeZero p := ⟨hp.ne'⟩
  simp only [baseCoeff, ZMod.val_natCast, Nat.mod_mod] at hEq
  rw [hEq]

/-- Explicit polynomial-time RS block extraction: reads `N` bits of seed `s` at positions
`x * p + rsEval p x k i` for `x = 0, ..., N - 1`. -/
private def rsBlock (p N k i : ℕ) (s : List Bool) : List Bool :=
  (List.range N).map fun x => s.getD (x * p + rsEval p x k i) false

/-- Certificate that `rsEval` is polynomial-time in unary `(p, x, k, i)`. -/
private lemma computableInPolyTime_rsEval :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => rsEval q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  unfold rsEval
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let encSt := encPair (encPair encUnary encUnary) encUnary
  have hstep : ComputableInPolyTime (fun a : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => rsEvalStep a.1 a.2)
      (encPair (encPair encUnary encUnary) encSt) encSt := by
    unfold rsEvalStep
    exact ite_decide (decide_eq' ((fst encUnary encUnary).comp (fst _ _)) (const 0))
      (const ((0, 0), 0)) (by fun_prop)
  have hsz : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => 4 * q.2 + 8 * q.1.1.1 + 16)
      encIn encUnary := by fun_prop
  obtain ⟨heff, _⟩ := iterateWith_spec (encIn := encIn) (encPar := encPair encUnary encUnary)
    (encState := encSt)
    (par := fun q => q.1.1) (count := fun q => q.1.2) (init := fun q => ((q.2, 1 % q.1.1.1), 0))
    (step := rsEvalStep) (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (fun q _ st => st.1.1 ≤ q.2 ∧ st.1.2 ≤ q.1.1.1 + 1 ∧ st.2 ≤ q.1.1.1 + 1)
    (fun q => ⟨le_rfl, (Nat.mod_le 1 q.1.1.1).trans (by omega), Nat.zero_le _⟩)
    (fun q _ st _ h => by
      dsimp only [rsEvalStep]
      rcases Nat.eq_zero_or_pos q.1.1.1 with hp0 | hp
      · simp only [hp0, ↓reduceIte]; exact ⟨Nat.zero_le _, by omega, by omega⟩
      · simp only [hp.ne', ↓reduceIte]
        exact ⟨(Nat.div_le_self _ _).trans h.1, (Nat.mod_lt _ hp).le.trans (by omega),
          (Nat.mod_lt _ hp).le.trans (by omega)⟩)
    (size := fun q => 4 * q.2 + 8 * q.1.1.1 + 16)
    (by simpa only [encUnary_apply, List.length_replicate] using hsz.polyBounded_length)
    (fun q _ st _ h => by
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact heff.snd'

private lemma computableInPolyTime_rsBlock :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool => rsBlock q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBits)
      encBits := by
  unfold rsBlock
  let encQ := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBits
  let encA := encPair encQ encUnary
  have hN : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool => q.1.1.1.2)
      encQ encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ => r.1.1)
      encA (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) :=
    (fst _ encBits).comp (fst encQ encUnary)
  have hp : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ => r.1.1.1.1.1)
      encA encUnary :=
    (fst encUnary encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp hq))
  have hk : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ => r.1.1.1.2)
      encA encUnary := (snd _ encUnary).comp ((fst _ encUnary).comp hq)
  have hi : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ => r.1.1.2)
      encA encUnary := (snd _ encUnary).comp hq
  have hx : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ => r.2)
      encA encUnary := snd encQ encUnary
  have hs : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ => r.1.2)
      encA (encList encBool) :=
    bitsToList.comp ((snd _ encBits).comp (fst encQ encUnary))
  have heval : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
        rsEval r.1.1.1.1.1 r.2 r.1.1.1.2 r.1.1.2)
      encA encUnary :=
    computableInPolyTime_rsEval.comp (((hp.prod hx).prod hk).prod hi)
  have hpos : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
        r.2 * r.1.1.1.1.1 + rsEval r.1.1.1.1.1 r.2 r.1.1.1.2 r.1.1.2)
      encA encUnary :=
    unary_add.comp ((unary_mul.comp (hx.prod hp)).prod heval)
  have hbit : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
        r.1.2.getD (r.2 * r.1.1.1.1.1 + rsEval r.1.1.1.1.1 r.2 r.1.1.1.2 r.1.1.2) false)
      encA encBool :=
    listGetDWithInput (encA := encBool) hs hpos false
  exact listToBits.comp (mapWithInput
    (f := fun q x => q.2.getD (x * q.1.1.1.1 + rsEval q.1.1.1.1 x q.1.1.2 q.1.2) false)
    (unary_range' hN) hbit)

/-- Embedding of `Fin N × ZMod p` into `Fin m` via `(x, y) ↦ x * p + y.val`. -/
private def rsEmbed {p N m : ℕ} (hp : p.Prime) (hNp : N ≤ p) (hpm : p * p ≤ m) :
    Fin N × ZMod p ↪ Fin m :=
  have : NeZero p := ⟨hp.ne_zero⟩
  ⟨fun xy => ⟨xy.1.val * p + xy.2.val, by
      have h1 : xy.1.val < p := xy.1.isLt.trans_le hNp
      have h2 : xy.2.val < p := ZMod.val_lt xy.2
      have h3 : (xy.1.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p h1
      rw [Nat.add_mul, one_mul] at h3
      omega⟩,
    fun xy₁ xy₂ h => by
      have hval : xy₁.1.val * p + xy₁.2.val = xy₂.1.val * p + xy₂.2.val := congrArg Fin.val h
      have hlt1 : xy₁.2.val < p := ZMod.val_lt xy₁.2
      have hlt2 : xy₂.2.val < p := ZMod.val_lt xy₂.2
      have hx : xy₁.1.val = xy₂.1.val := by
        have hd1 : (xy₁.1.val * p + xy₁.2.val) / p = xy₁.1.val := by
          rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt1, add_zero]
        have hd2 : (xy₂.1.val * p + xy₂.2.val) / p = xy₂.1.val := by
          rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt2, add_zero]
        rw [← hd1, hval, hd2]
      have hy : xy₁.2.val = xy₂.2.val := by rw [hx] at hval; omega
      exact Prod.ext (Fin.ext hx) (ZMod.val_injective p hy)⟩

private lemma rsEmbed_apply_val {p N m : ℕ} (hp : p.Prime) (hNp : N ≤ p) (hpm : p * p ≤ m)
    (xy : Fin N × ZMod p) :
    (rsEmbed hp hNp hpm xy).val = xy.1.val * p + xy.2.val := rfl

/-- Exact correspondence between `rsBlock` and the Reed–Solomon `NisanWigderson.Design`
embedded into `Fin m` by `(x, y) ↦ x * p + y.val`. -/
private noncomputable def rsNWDesign {p N k n m : ℕ} (hp : p.Prime) (hNp : N ≤ p)
    (hnp : n ≤ p ^ k) (hpm : p * p ≤ m) : Design m N (k - 1) n :=
  have : Fact p.Prime := ⟨hp⟩
  have hdes := isDesign_rsDesign (q := p) (m := N) (k := k) hNp
  Design.ofFamily (rsDesign p N k) hdes.1 (fun _ _ => hdes.2 _ _)
    ⟨fun i : Fin n => baseCoeff p k i.val, fun i j hij => Fin.ext <|
      baseCoeff_injOn hp.pos (i.isLt.trans_le hnp) (j.isLt.trans_le hnp) hij⟩
    (rsEmbed hp hNp hpm)

private lemma ofFn_restrict_rsNWDesign {p N k n m : ℕ} (hp : p.Prime) (hNp : N ≤ p)
    (hnp : n ≤ p ^ k) (hpm : p * p ≤ m) (i : Fin n) (z : BitString m) :
    List.ofFn ((rsNWDesign hp hNp hnp hpm).restrict i z) =
      rsBlock p N k i.val (List.ofFn z) := by
  have : Fact p.Prime := ⟨hp⟩
  set D := rsNWDesign hp hNp hnp hpm
  let f : Fin N ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun x : Fin N => ⟨x.val * p + rsEval p x.val k i.val, by
      have h1 : x.val < p := x.isLt.trans_le hNp
      have h2 : rsEval p x.val k i.val < p := (rsEvalStep_iterate_spec p x.val i.val hp.pos k).2.2.1
      have h3 : (x.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p h1
      rw [Nat.add_mul, one_mul] at h3
      omega⟩)
    (fun x₁ x₂ hlt => by
      have h2 : rsEval p x₁.val k i.val < p :=
        (rsEvalStep_iterate_spec p x₁.val i.val hp.pos k).2.2.1
      change x₁.val * p + rsEval p x₁.val k i.val < x₂.val * p + rsEval p x₂.val k i.val
      have hmul : (x₁.val + 1) * p ≤ x₂.val * p := Nat.mul_le_mul_right p hlt
      rw [Nat.add_mul, one_mul] at hmul
      omega)
  have hrange : Set.range f = (D.block i : Set (Fin m)) := by
    ext u
    rw [Set.mem_range, Finset.mem_coe]
    have hblk : D.block i = (rsDesign p N k (baseCoeff p k i.val)).map (rsEmbed hp hNp hpm) := rfl
    rw [hblk, Finset.mem_map]
    simp only [rsDesign, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x, ∑ r : Fin k, baseCoeff p k i.val r * (x.val : ZMod p) ^ r.val), ⟨x, rfl⟩, ?_⟩
      apply Fin.ext
      rw [rsEmbed_apply_val]
      change x.val * p + (∑ r : Fin k, baseCoeff p k i.val r * (x.val : ZMod p) ^ r.val).val =
        x.val * p + rsEval p x.val k i.val
      congr 1
      have hspec := rsEvalStep_iterate_spec p x.val i.val hp.pos k
      have hcast : ((rsEval p x.val k i.val : ℕ) : ZMod p) =
          ∑ r : Fin k, baseCoeff p k i.val r * (x.val : ZMod p) ^ r.val := hspec.2.2.2
      rw [← hcast, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt hspec.2.2.1
    · rintro ⟨xy, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, Fin.ext ?_⟩
      rw [rsEmbed_apply_val]
      change x.val * p + rsEval p x.val k i.val =
        x.val * p + (∑ r : Fin k, baseCoeff p k i.val r * (x.val : ZMod p) ^ r.val).val
      congr 1
      have hspec := rsEvalStep_iterate_spec p x.val i.val hp.pos k
      have hcast : ((rsEval p x.val k i.val : ℕ) : ZMod p) =
          ∑ r : Fin k, baseCoeff p k i.val r * (x.val : ZMod p) ^ r.val := hspec.2.2.2
      rw [← hcast, ZMod.val_natCast]
      exact (Nat.mod_eq_of_lt hspec.2.2.1).symm
  have hemb : (D.block i).orderEmbOfFin (D.card_block i) = f :=
    (Finset.orderEmbOfFin_unique' (D.card_block i) fun x =>
      Finset.mem_coe.1 (hrange ▸ ⟨x, rfl⟩)).symm
  refine List.ext_getElem (by simp [rsBlock]) fun x hx1 hx2 => ?_
  rw [List.length_ofFn] at hx1
  simp only [rsBlock, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [Design.restrict, hemb]
  have hlt : x * p + rsEval p x k i.val < m := (f ⟨x, hx1⟩).isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some,
    List.getElem_ofFn]
  rfl

/-! ### Variable-`M` STV hardness encoding in polynomial time (padded) -/

/-- Unary exponentiation by a fixed constant `e : ℕ` is polynomial-time. -/
private lemma computableInPolyTime_unary_pow_const (e : ℕ) :
    ComputableInPolyTime (fun x : ℕ => x ^ e) encUnary encUnary := by
  induction e with
  | zero => simpa using (const (encIn := encUnary) (encOut := encUnary) 1)
  | succ e ih =>
    simpa only [pow_succ, Function.comp_def] using unary_mul.comp (ih.prod id')

/-- Context record for evaluating one output bit of the padded STV-RS generator. -/
private abbrev PRGCtx : Type :=
  ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) ×
    ((List (List Bool) × List (List Bool)) × List (List (List Bool))))

private def encPRGCtx : PRGCtx ↪ List Bool :=
  encPair
    (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      encBits)
    (encPair (encPair (encList encBits) (encList encBits)) encTable)

private def subexpPRGBit (q : PRGCtx × ℕ) : Bool :=
  let p := q.1.1.1.1.1.1.1
  let N := q.1.1.1.1.1.1.2
  let lam := q.1.1.1.1.1.2
  let M := q.1.1.1.1.2
  let b := q.1.1.1.2
  let s := q.1.1.2
  let E := q.1.2.1.1
  let pts := q.1.2.1.2
  let tab := q.1.2.2
  let i := q.2
  let y := rsBlock p N (lam + 1) i s
  traceBit ((y.drop (M * (4 * b))).take (4 * b))
    (ldeVal tab (4 * b) b M E pts
      ((List.range M).map fun j => (y.drop (j * (4 * b))).take (4 * b)))

private lemma computableInPolyTime_subexpPRGBit :
    ComputableInPolyTime subexpPRGBit (encPair encPRGCtx encUnary) encBool := by
  let encT := encPair encPRGCtx encUnary
  let encL := encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    encUnary) encBits
  let encR := encPair (encPair (encList encBits) (encList encBits)) encTable
  have hleft : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.1) encT encL :=
    (fst encL encR).comp (fst encPRGCtx encUnary)
  have hright : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.2) encT encR :=
    (snd encL encR).comp (fst encPRGCtx encUnary)
  have hnums := (fst _ encBits).comp hleft
  have hbq : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.1.1.2) encT encUnary :=
    (snd _ encUnary).comp hnums
  have hMq : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.1.1.1.2) encT encUnary :=
    (snd _ encUnary).comp ((fst _ encUnary).comp hnums)
  have hlamq := (snd _ encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp hnums))
  have hpNq := (fst _ encUnary).comp ((fst _ encUnary).comp ((fst _ encUnary).comp hnums))
  have hlam1 : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.1.1.1.1.2 + 1) encT encUnary :=
    unary_add.comp (hlamq.prod (const 1))
  have hsq : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.1.2) encT encBits :=
    (snd _ encBits).comp hleft
  have hy : ComputableInPolyTime
      (fun q : PRGCtx × ℕ =>
        rsBlock q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 (q.1.1.1.1.1.2 + 1) q.2 q.1.1.2)
      encT encBits :=
    computableInPolyTime_rsBlock.comp
      (((hpNq.prod hlam1).prod (snd encPRGCtx encUnary)).prod hsq)
  have h4bq : ComputableInPolyTime (fun q : PRGCtx × ℕ => 4 * q.1.1.1.2) encT encUnary :=
    unary_mul.comp ((const 4).prod hbq)
  have hEq : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.2.1.1) encT (encList encBits) :=
    (fst (encList encBits) (encList encBits)).comp ((fst _ encTable).comp hright)
  have hptsq : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.2.1.2) encT (encList encBits) :=
    (snd (encList encBits) (encList encBits)).comp ((fst _ encTable).comp hright)
  have htabq : ComputableInPolyTime (fun q : PRGCtx × ℕ => q.1.2.2) encT encTable :=
    (snd _ encTable).comp hright
  have hxs : ComputableInPolyTime
      (fun q : PRGCtx × ℕ =>
        (List.range q.1.1.1.1.2).map fun j =>
          ((rsBlock q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 (q.1.1.1.1.1.2 + 1) q.2 q.1.1.2).drop
            (j * (4 * q.1.1.1.2))).take (4 * q.1.1.1.2))
      encT (encList encBits) :=
    mapWithInput (unary_range' hMq)
      (bitsTakeWithInput
        (bitsDropWithInput (hy.comp (fst encT encUnary))
          (unary_mul.comp ((snd encT encUnary).prod (h4bq.comp (fst encT encUnary)))))
        (h4bq.comp (fst encT encUnary)))
  exact computableInPolyTime_traceBit'
    (bitsTakeWithInput (bitsDropWithInput hy (unary_mul.comp (hMq.prod h4bq))) h4bq)
    (computableInPolyTime_ldeVal' htabq h4bq hbq hMq hEq hptsq hxs)

private def subexpPRGMain (p : PRGCtx × ℕ) : List Bool :=
  (List.range p.2).map fun i => subexpPRGBit (p.1, i)

private lemma computableInPolyTime_subexpPRGMain :
    ComputableInPolyTime subexpPRGMain (encPair encPRGCtx encUnary) encBits := by
  have hmap := mapWithInput (encIn := encPair encPRGCtx encUnary)
    (encA := encUnary) (encB := encBool) (list := fun p => List.range p.2)
    (f := fun p i => subexpPRGBit (p.1, i))
    (unary_range' (snd encPRGCtx encUnary))
    (computableInPolyTime_subexpPRGBit.comp
      (((fst encPRGCtx encUnary).comp (fst (encPair encPRGCtx encUnary) encUnary)).prod
        (snd (encPair encPRGCtx encUnary) encUnary)))
  exact listToBits.comp hmap

/-- Parameterized padded STV generator with variable `M`, `b`, `N`, `p` capped by `Nat.log 2 P`. -/
private def subexpPRGPadded (e n₀ : ℕ) (gA : List Bool → Bool) (inp : (ℕ × List Bool) × ℕ) :
    List Bool :=
  let n := inp.1.1
  let s := inp.1.2
  let P := inp.2
  let lam := Nat.log 2 (n + 2) + 1
  let logP := Nat.log 2 P
  let M := min ((40 * (200 * lam)) ^ e) logP
  let b := min (200 * lam) (logP / (4 * (M + 1)))
  let N := 4 * (M + 1) * b
  let p := leastPrimeGe N
  if n < n₀ then
    s.take (min n n₀)
  else if b = 0 then
    List.replicate (min n P) false
  else
    let ctx : PRGCtx :=
      ((((((p, N), lam), M), b), s),
        ((BitString.enumList b,
          (BitString.enumList (M * b)).filter fun z => gA (z.take (M * b))),
         fieldTable (4 * b)))
    subexpPRGMain (ctx, min n P)

private lemma computableInPolyTime_subexpPRGPadded (e n₀ : ℕ) {gA : List Bool → Bool} {kA : ℕ}
    (hgA : ComputableInO gA encBits encBool (fun y => 2 ^ (kA * y.length))
      fun y => 2 ^ (kA * y.length)) :
    ComputableInPolyTime (subexpPRGPadded e n₀ gA)
      (encPair (encPair encNat encBits) encUnary) encBits := by
  let encIn := encPair (encPair encNat encBits) encUnary
  have hn : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => x.1.1) encIn encNat :=
    (fst encNat encBits).comp (fst _ _)
  have hs : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => x.1.2) encIn encBits :=
    (snd encNat encBits).comp (fst _ _)
  have hP : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => x.2) encIn encUnary :=
    snd _ _
  have hlam : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => Nat.log 2 (x.1.1 + 2) + 1)
      encIn encUnary := by
    have hn2 : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => x.1.1 + 2) encIn encNat :=
      binary_add.comp (hn.prod (const 2))
    exact unary_add.comp ((binary_log_two.comp hn2).prod (const 1))
  have hlogP : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => Nat.log 2 x.2)
      encIn encUnary := unary_log_two.comp hP
  have hMraw : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ => (40 * (200 * (Nat.log 2 (x.1.1 + 2) + 1))) ^ e)
      encIn encUnary :=
    (computableInPolyTime_unary_pow_const e).comp (by fun_prop)
  have hM : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ =>
        min ((40 * (200 * (Nat.log 2 (x.1.1 + 2) + 1))) ^ e) (Nat.log 2 x.2))
      encIn encUnary := by
    simpa only [Nat.min_def] using ite_decide (unary_le' hMraw hlogP) hMraw hlogP
  have hdiv : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ =>
        Nat.log 2 x.2 / (4 * (min ((40 * (200 * (Nat.log 2 (x.1.1 + 2) + 1))) ^ e)
          (Nat.log 2 x.2) + 1)))
      encIn encUnary := by fun_prop
  have hbraw : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ => 200 * (Nat.log 2 (x.1.1 + 2) + 1)) encIn encUnary := by
    fun_prop
  have hb : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ =>
        min (200 * (Nat.log 2 (x.1.1 + 2) + 1))
          (Nat.log 2 x.2 / (4 * (min ((40 * (200 * (Nat.log 2 (x.1.1 + 2) + 1))) ^ e)
            (Nat.log 2 x.2) + 1))))
      encIn encUnary := by
    simpa only [Nat.min_def] using ite_decide (unary_le' hbraw hdiv) hbraw hdiv
  let Mfn (x : (ℕ × List Bool) × ℕ) : ℕ :=
    min ((40 * (200 * (Nat.log 2 (x.1.1 + 2) + 1))) ^ e) (Nat.log 2 x.2)
  let bfn (x : (ℕ × List Bool) × ℕ) : ℕ :=
    min (200 * (Nat.log 2 (x.1.1 + 2) + 1)) (Nat.log 2 x.2 / (4 * (Mfn x + 1)))
  let Nfn (x : (ℕ × List Bool) × ℕ) : ℕ := 4 * (Mfn x + 1) * bfn x
  have hN : ComputableInPolyTime Nfn encIn encUnary := by
    dsimp only [Nfn, Mfn, bfn]; fun_prop
  have hp : ComputableInPolyTime (fun x => leastPrimeGe (Nfn x)) encIn encUnary :=
    computableInPolyTime_leastPrimeGe.comp hN
  -- Bounds relative to `P`: `Nfn x ≤ Nat.log 2 x.2`, hence `2 ^ (Mfn x * bfn x) ≤ x.2 + 1`, etc.
  have hN_le_logP (x : (ℕ × List Bool) × ℕ) : Nfn x ≤ Nat.log 2 x.2 := by
    dsimp only [Nfn, bfn]
    have hle := Nat.min_le_right (200 * (Nat.log 2 (x.1.1 + 2) + 1))
      (Nat.log 2 x.2 / (4 * (Mfn x + 1)))
    exact (Nat.mul_le_mul_left _ hle).trans (Nat.mul_div_le _ _)
  have h2log (x : (ℕ × List Bool) × ℕ) : 2 ^ Nat.log 2 x.2 ≤ x.2 + 1 := by
    rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hlenP : PolyBounded (fun x : (ℕ × List Bool) × ℕ => (encIn x).length) (fun x => x.2 + 1) :=
    (hP.polyBounded).add (.const 1)
  have hb_pow : PolyBounded (fun x : (ℕ × List Bool) × ℕ => (encIn x).length)
      (fun x => 2 ^ bfn x) :=
    hlenP.mono fun x => (Nat.pow_le_pow_right (by norm_num) (by
      have := hN_le_logP x; dsimp only [Nfn] at this; nlinarith)).trans (h2log x)
  have hMb_pow : PolyBounded (fun x : (ℕ × List Bool) × ℕ => (encIn x).length)
      (fun x => 2 ^ (Mfn x * bfn x)) :=
    hlenP.mono fun x => (Nat.pow_le_pow_right (by norm_num) (by
      have := hN_le_logP x; dsimp only [Nfn] at this; nlinarith)).trans (h2log x)
  have hMb_kA : PolyBounded (fun x : (ℕ × List Bool) × ℕ => (encIn x).length)
      (fun x => 2 ^ (kA * (Mfn x * bfn x))) :=
    (hlenP.pow kA).mono fun x => by
      rw [mul_comm kA, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by norm_num) (by
        have := hN_le_logP x; dsimp only [Nfn] at this; nlinarith)).trans (h2log x)) kA
  have hE : ComputableInPolyTime (fun x => BitString.enumList (bfn x)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hb hb_pow
  have hMb : ComputableInPolyTime (fun x => Mfn x * bfn x) encIn encUnary := by
    dsimp only [Mfn, bfn]; fun_prop
  have hEn : ComputableInPolyTime (fun x => BitString.enumList (Mfn x * bfn x))
      encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hMb hMb_pow
  have htest := ComputableInO.computableInPolyTime_take
    (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left kA h)) hgA hMb hMb_kA
  have hpts : ComputableInPolyTime
      (fun x => (BitString.enumList (Mfn x * bfn x)).filter fun z => gA (z.take (Mfn x * bfn x)))
      encIn (encList encBits) :=
    filterWithInput hEn htest
  have h4b : ComputableInPolyTime (fun x => 4 * bfn x) encIn encUnary := by
    dsimp only [bfn]; fun_prop
  have hpow : ComputableInPolyTime (fun x => 2 ^ (4 * bfn x + 1)) encIn encUnary := by
    refine binary_to_unary_bounded (binary_two_pow.comp (by fun_prop))
      (bound := fun x => 2 * x.2 + 2) (by fun_prop) fun x => ?_
    have h4le : 4 * bfn x ≤ Nat.log 2 x.2 := by
      have := hN_le_logP x; dsimp only [Nfn] at this; nlinarith
    have := (Nat.pow_le_pow_right (by norm_num) h4le).trans (h2log x)
    rw [pow_succ]; omega
  have hmod : ComputableInPolyTime (fun x => modulusBits (4 * bfn x)) encIn encBits := by
    simpa only [modulusBits, Function.comp_def] using
      computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hpow.prod h4b))
  have htab : ComputableInPolyTime (fun x => fieldTable (4 * bfn x)) encIn encTable := by
    unfold fieldTable
    exact computableInPolyTime_powerMulTable.comp hmod
  -- Precomputed context for the outer `List.range (min n P)` map
  let ctxFn (x : (ℕ × List Bool) × ℕ) : PRGCtx :=
    ((((((leastPrimeGe (Nfn x), Nfn x), Nat.log 2 (x.1.1 + 2) + 1), Mfn x), bfn x), x.1.2),
      ((BitString.enumList (bfn x),
        (BitString.enumList (Mfn x * bfn x)).filter fun z => gA (z.take (Mfn x * bfn x))),
       fieldTable (4 * bfn x)))
  have hctx : ComputableInPolyTime ctxFn encIn encPRGCtx := by
    dsimp only [ctxFn, encPRGCtx]
    exact (((((hp.prod hN).prod hlam).prod hM).prod hb).prod hs).prod ((hE.prod hpts).prod htab)
  have hminP : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => min x.1.1 x.2)
      encIn encUnary :=
    binary_min_unary' hP hn |>.of_enc_eq fun x => by simp [Nat.min_comm]
  have hmin0 : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => min x.1.1 n₀)
      encIn encUnary :=
    binary_min_unary' (const n₀) hn |>.of_enc_eq fun x => by simp [Nat.min_comm]
  have htake0 : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => x.1.2.take (min x.1.1 n₀))
      encIn encBits :=
    bitsTakeWithInput hs hmin0
  have hrepP : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ℕ => List.replicate (min x.1.1 x.2) false)
      encIn encBits := by
    have : ComputableInPolyTime (fun k : ℕ => List.replicate k false) encUnary encBits := by
      have hm := mapWithInput (encIn := encUnary) (encA := encUnary) (encB := encBool)
        (list := List.range) (f := fun _ _ => false)
        (unary_range' id') (const false)
      simpa only [List.map_const', List.length_range, Function.comp_def] using listToBits.comp hm
    exact this.comp hminP
  have hmain := computableInPolyTime_subexpPRGMain.comp (hctx.prod hminP)
  have hcomb := ite_decide (binary_lt' hn (const n₀)) htake0
    (ite_decide (decide_eq' hb (const 0)) hrepP hmain)
  exact hcomb.of_enc_eq fun _ => rfl

/-! ### Main theorem `\label{lm:pseudorandom}` (`section2.tex:109-114`) -/

/-- Exact uniformity of the `n`-bit prefix projection from `{0,1}^m` (`n ≤ m`). -/
private lemma card_filter_prefix_div {n m : ℕ} (hnm : n ≤ m) (P : BitString n → Prop)
    [DecidablePred P] :
    (#(univ.filter fun y : BitString m => P (fun i : Fin n => y (Fin.castLE hnm i))) : ℝ) /
        (2 : ℝ) ^ m =
      (#(univ.filter fun x : BitString n => P x) : ℝ) / (2 : ℝ) ^ n := by
  let e : BitString m ≃ BitString n × BitString (m - n) :=
    { toFun := fun y =>
        (fun i => y (Fin.castLE hnm i), fun j => y ⟨n + j.val, by omega⟩)
      invFun := fun p k =>
        if hk : k.val < n then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - n, by omega⟩
      left_inv := fun y => by
        funext k
        by_cases hk : k.val < n
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨x, z⟩ => by
        ext i
        · simp [i.isLt]
        · simp only [show ¬ n + i.val < n by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega }
  let A : Finset (BitString n) := univ.filter fun x => P x
  let B : Finset (BitString m) :=
    univ.filter fun y => P (fun i : Fin n => y (Fin.castLE hnm i))
  have hcard : #B = #A * 2 ^ (m - n) := by
    have hbij : #B = #(A ×ˢ (univ : Finset (BitString (m - n)))) := by
      refine Finset.card_bij (fun y _ => e y) (fun y hy => ?_)
        (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
      · simp only [B, mem_filter, mem_univ, true_and] at hy
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hy⟩, mem_univ _⟩
      · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        have hp1 : P p.1 := (mem_filter.1 (mem_product.1 hp).1).2
        simp only [B, mem_filter, mem_univ, true_and]
        have hfst : (fun i : Fin n => e.symm p (Fin.castLE hnm i)) = p.1 := by
          funext i; simp [e, i.isLt]
        rwa [hfst]
    rw [hbij, card_product, card_univ, BitString.card]
  have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ n * (2 : ℝ) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hnm]
  change (#B : ℝ) / (2 : ℝ) ^ m = (#A : ℝ) / (2 : ℝ) ^ n
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2m]
  have hpos : (2 : ℝ) ^ (m - n) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hpos]

private lemma encodedSlice_eq_of_eq_ofFn (L : Language Bool) (M N : ℕ)
    {y : List Bool} {v : BitString N} (hy : y = List.ofFn v) :
    encodedSlice L M y.length (fun j : Fin y.length => y[j]) = encodedSlice L M N v := by
  subst hy
  have hcongr : ∀ (k : ℕ) (hk : k = N) (w : BitString k),
      (∀ j : Fin k, w j = v ⟨j.val, hk ▸ j.isLt⟩) →
      encodedSlice L M k w = encodedSlice L M N v := by
    rintro _ rfl w hw
    congr 1; funext j; exact hw j
  exact hcongr (List.ofFn v).length List.length_ofFn
    (fun j : Fin (List.ofFn v).length => (List.ofFn v)[j]) fun j => List.getElem_ofFn j.isLt

/-- **Theorem `\label{lm:pseudorandom}`** (`section2.tex:109-114`):
If there exists `A ∈ E` and `ε > 0` with `circuitComplexity A m ≥ 2 ^ (m ^ ε)` for all
sufficiently large `m`, then there exist `k > 0` and a PRG family `G` with seed length
`m(n) = (⌊log₂(n + 2)⌋ + 1) ^ k` running in time `2 ^ O(m(n))` that `(1 / n)`-fools every
size-`n` De Morgan circuit. -/
theorem theorem_pseudorandom {A : Set (List Bool)} {ε : ℝ}
    (hAE : A ∈ E encBits) (hε : 0 < ε)
    (hhard : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ ((m : ℝ) ^ ε) ≤ (circuitComplexity A m : ℝ)) :
    ∃ k : ℕ, 0 < k ∧
      ∃ G : ℕ → List Bool → List Bool,
        IsPRGFamily (fun n => (Nat.log 2 (n + 2) + 1) ^ k) G := by
  classical
  -- Choose integer `e ≥ 1` with `1 / e ≤ ε`
  obtain ⟨e, he_gt⟩ := exists_nat_gt (1 / ε)
  have he1 : 1 ≤ e := by
    have hpos : (0 : ℝ) < 1 / ε := by positivity
    have : (0 : ℝ) < e := hpos.trans he_gt
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 0 < e)
  have he_inv : (1 : ℝ) / e ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < e)]
    have := (div_lt_iff₀ hε).1 he_gt
    linarith
  let k₀ : ℕ := 2 * e + 5
  have hk₀_pos : 0 < k₀ := by omega
  let lamFn (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1
  let mLen₀ (n : ℕ) : ℕ := (lamFn n) ^ k₀
  let bFn (n : ℕ) : ℕ := 200 * lamFn n
  let MFn (n : ℕ) : ℕ := (40 * bFn n) ^ e
  let NFn (n : ℕ) : ℕ := 4 * (MFn n + 1) * bFn n
  -- Decider for `A ∈ E`
  obtain ⟨kA, hkA⟩ := mem_E_iff.1 hAE
  obtain ⟨gA, hgA, hgAO⟩ := exists_computableInO_of_mem_DTIME hkA
  let ALang : Language Bool := A
  have hgALang : ∀ z, z ∈ ALang ↔ gA z = true := hgA
  -- Eventually all parameter inequalities hold for `n ≥ n₀`
  have hlam_tend : Tendsto lamFn atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun B => ⟨2 ^ B, fun n hn => by
      dsimp only [lamFn]
      have : B ≤ Nat.log 2 (n + 2) := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
      omega⟩
  -- 1) Worst-case hardness at length `MFn n * bFn n`
  have hMb_tend : Tendsto (fun n => MFn n * bFn n) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun B =>
      (Filter.tendsto_atTop_atTop.1 hlam_tend B).imp fun n₀ hn₀ n hn => by
        have hlam := hn₀ n hn
        have hM1 : 1 ≤ MFn n := Nat.one_le_pow _ _ (by dsimp [bFn, lamFn]; omega)
        have hb : B ≤ bFn n := by dsimp [bFn]; omega
        exact hb.trans (Nat.le_mul_of_pos_left _ hM1)
  have hev_hard : ∀ᶠ n in atTop,
      2 ^ (40 * bFn n) ≤ complexity interpretation (single (ALang.slice (MFn n * bFn n))) := by
    filter_upwards [hMb_tend.eventually hhard, eventually_ge_atTop 1] with n hn _
    have hb1 : 1 ≤ bFn n := by dsimp [bFn, lamFn]; omega
    have hMpos : (1 : ℝ) ≤ (MFn n : ℝ) := by
      exact_mod_cast (Nat.one_le_pow e (40 * bFn n) (by omega) : 1 ≤ MFn n)
    have hMb_ge : (MFn n : ℝ) ≤ ((MFn n * bFn n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (MFn n) (by omega)
    have hpow1 : ((40 * bFn n : ℕ) : ℝ) ≤ ((MFn n * bFn n : ℕ) : ℝ) ^ ε := by
      have h1 : ((40 * bFn n : ℕ) : ℝ) = ((MFn n : ℝ)) ^ ((1 : ℝ) / e) := by
        dsimp [MFn]
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hene : (e : ℝ) ≠ 0 := by positivity
        rw [mul_one_div_cancel hene, Real.rpow_one]
      rw [h1]
      calc (MFn n : ℝ) ^ ((1 : ℝ) / e)
          ≤ (MFn n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hMpos he_inv
        _ ≤ ((MFn n * bFn n : ℕ) : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hMb_ge hε.le
    have h2 : (2 : ℝ) ^ ((40 * bFn n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((MFn n * bFn n : ℕ) : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow1
    rw [Real.rpow_natCast] at h2
    exact_mod_cast h2.trans hn
  -- 2) STV schedule growth condition `(2^27 * M^3 + 4608 * M + 128) * b^6 ≤ 2 ^ (b / 4)`
  have hev_stv : ∀ᶠ n in atTop,
      (2 ^ 27 * MFn n ^ 3 + 4608 * MFn n + 128) * bFn n ^ 6 ≤ 2 ^ (bFn n / 4) := by
    have hpoly := Nat.eventually_mul_pow_le_pow_div
      ((2 ^ 27 + 4608 + 128) * (40 ^ e) ^ 3) (3 * e + 6) 4 one_lt_two (by positivity)
    have hb_tend : Tendsto bFn atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun B =>
        (Filter.tendsto_atTop_atTop.1 hlam_tend B).imp fun n₀ hn₀ n hn => by
          have := hn₀ n hn; dsimp [bFn]; omega
    filter_upwards [hb_tend.eventually hpoly, eventually_ge_atTop 1] with n hn _
    have hb1 : 1 ≤ bFn n := by dsimp [bFn, lamFn]; omega
    have hM1 : 1 ≤ MFn n := Nat.one_le_pow _ _ (by omega)
    have hM_le : MFn n ≤ MFn n ^ 3 := Nat.le_self_pow (by omega) _
    have hM3 : MFn n ^ 3 = (40 ^ e) ^ 3 * bFn n ^ (3 * e) := by
      dsimp [MFn]
      rw [← pow_mul, mul_pow, pow_mul, mul_comm e 3]
    have hlhs : (2 ^ 27 * MFn n ^ 3 + 4608 * MFn n + 128) * bFn n ^ 6 ≤
        ((2 ^ 27 + 4608 + 128) * (40 ^ e) ^ 3) * bFn n ^ (3 * e + 6) := by
      have h1 : 2 ^ 27 * MFn n ^ 3 + 4608 * MFn n + 128 ≤ (2 ^ 27 + 4608 + 128) * MFn n ^ 3 := by
        nlinarith
      calc (2 ^ 27 * MFn n ^ 3 + 4608 * MFn n + 128) * bFn n ^ 6
          ≤ ((2 ^ 27 + 4608 + 128) * MFn n ^ 3) * bFn n ^ 6 := Nat.mul_le_mul_right _ h1
        _ = ((2 ^ 27 + 4608 + 128) * (40 ^ e) ^ 3) * (bFn n ^ (3 * e) * bFn n ^ 6) := by
          rw [hM3]; ring
        _ = ((2 ^ 27 + 4608 + 128) * (40 ^ e) ^ 3) * bFn n ^ (3 * e + 6) := by rw [pow_add]
    exact hlhs.trans hn
  -- 3) Seed length dominance: `(2 * max (NFn n) 2) ^ 2 ≤ mLen₀ n` and NW circuit-size slack
  have hev_seed : ∀ᶠ n in atTop,
      4 ≤ lamFn n ∧ (2 * max (NFn n) 2) ^ 2 ≤ mLen₀ n ∧ n < 2 ^ mLen₀ n ∧
      n + 1 + n * (2 ^ lamFn n * (2 * lamFn n + 3) + 1) + 1 ≤ 2 ^ (4 * lamFn n) := by
    let C0 : ℕ := 1600 * (8000 ^ e + 1)
    filter_upwards [hlam_tend.eventually (eventually_ge_atTop (max C0 10)),
      eventually_ge_atTop 1] with n hlam _
    have hlam4 : 4 ≤ lamFn n := by omega
    have hlam10 : 10 ≤ lamFn n := by omega
    have hN_le : NFn n ≤ C0 * lamFn n ^ (e + 1) := by
      have hM_eq : MFn n = 8000 ^ e * lamFn n ^ e := by
        dsimp [MFn, bFn]; rw [show 40 * (200 * lamFn n) = 8000 * lamFn n by ring, mul_pow]
      have h1 : 1 ≤ lamFn n ^ e := Nat.one_le_pow _ _ (by omega)
      have hN_eq : NFn n = 800 * (MFn n + 1) * lamFn n := by dsimp [NFn, bFn]; ring
      rw [hN_eq, hM_eq]
      calc 800 * (8000 ^ e * lamFn n ^ e + 1) * lamFn n
          ≤ 800 * ((8000 ^ e + 1) * lamFn n ^ e) * lamFn n := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
            rw [Nat.add_mul, one_mul]
            exact Nat.add_le_add_left h1 _
        _ ≤ C0 * (lamFn n ^ e * lamFn n) := by
            rw [show 800 * ((8000 ^ e + 1) * lamFn n ^ e) * lamFn n =
              (800 * (8000 ^ e + 1)) * (lamFn n ^ e * lamFn n) by ring]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
        _ = C0 * lamFn n ^ (e + 1) := by rw [pow_succ]
    have hN2 : 2 ≤ NFn n := by
      have : 1 ≤ MFn n + 1 := Nat.succ_pos _
      have : 1 ≤ bFn n := by dsimp [bFn]; omega
      dsimp [NFn]
      exact (show 2 ≤ 4 * 1 * 1 by norm_num).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ‹1 ≤ MFn n + 1›) ‹1 ≤ bFn n›)
    have h2N : 2 * max (NFn n) 2 ≤ 2 * C0 * lamFn n ^ (e + 1) := by
      rw [max_eq_left hN2, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 hN_le
    have hsq : (2 * max (NFn n) 2) ^ 2 ≤ mLen₀ n := by
      have h2C : (2 * C0) ^ 2 ≤ lamFn n ^ 3 := by
        have hC_le : C0 ≤ lamFn n := by omega
        calc (2 * C0) ^ 2 = 4 * C0 ^ 2 := by ring
          _ ≤ 4 * lamFn n ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hC_le 2)
          _ ≤ lamFn n * lamFn n ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = lamFn n ^ 3 := by ring
      calc (2 * max (NFn n) 2) ^ 2
          ≤ (2 * C0 * lamFn n ^ (e + 1)) ^ 2 := Nat.pow_le_pow_left h2N 2
        _ = (2 * C0) ^ 2 * lamFn n ^ (2 * e + 2) := by
            rw [mul_pow, ← pow_mul]; congr 2; ring
        _ ≤ lamFn n ^ 3 * lamFn n ^ (2 * e + 2) := Nat.mul_le_mul_right _ h2C
        _ = mLen₀ n := by rw [← pow_add]; dsimp [mLen₀, k₀]; congr 1; omega
    have hn_lt_lam : n < 2 ^ lamFn n := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
      dsimp [lamFn]; omega
    have hlam_le_m : lamFn n ≤ mLen₀ n := by
      dsimp [mLen₀]; exact Nat.le_self_pow hk₀_pos.ne' _
    have hn_lt_m : n < 2 ^ mLen₀ n :=
      hn_lt_lam.trans_le (Nat.pow_le_pow_right (by norm_num) hlam_le_m)
    have hlin : 2 * lamFn n + 4 ≤ 2 ^ lamFn n := by
      have hpow : ∀ u ≥ 4, 2 * u + 4 ≤ 2 ^ u := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => norm_num
        | succ u hu ih => rw [pow_succ']; omega
      exact hpow (lamFn n) hlam4
    have hnw : n + 1 + n * (2 ^ lamFn n * (2 * lamFn n + 3) + 1) + 1 ≤ 2 ^ (4 * lamFn n) := by
      have h1 : 2 ^ lamFn n * (2 * lamFn n + 3) + 1 ≤ 2 ^ lamFn n * (2 * lamFn n + 4) := by
        have hpos : 1 ≤ 2 ^ lamFn n := Nat.one_le_two_pow
        calc 2 ^ lamFn n * (2 * lamFn n + 3) + 1
            ≤ 2 ^ lamFn n * (2 * lamFn n + 3) + 2 ^ lamFn n := Nat.add_le_add_left hpos _
          _ = 2 ^ lamFn n * (2 * lamFn n + 4) := by ring
      have h2 : 2 ^ lamFn n * (2 * lamFn n + 4) ≤ 2 ^ lamFn n * 2 ^ lamFn n :=
        Nat.mul_le_mul_left _ hlin
      have h3 : n * (2 ^ lamFn n * (2 * lamFn n + 3) + 1) ≤
          2 ^ lamFn n * (2 ^ lamFn n * 2 ^ lamFn n) :=
        Nat.mul_le_mul hn_lt_lam.le (h1.trans h2)
      have h4 : 2 ^ lamFn n * (2 ^ lamFn n * 2 ^ lamFn n) = 2 ^ (3 * lamFn n) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h5 : n + 2 ≤ 2 ^ (3 * lamFn n) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
        have hle : 2 ^ lamFn n ≤ 2 ^ (3 * lamFn n) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        dsimp [lamFn] at hle ⊢; omega
      have h6 : 2 * 2 ^ (3 * lamFn n) ≤ 2 ^ (4 * lamFn n) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact ⟨hlam4, hsq, hn_lt_m, hnw⟩
  -- Pick a single threshold `n₀ ≥ 1` where all three eventual properties hold for all `n ≥ n₀`
  have hev_all := (hev_hard.and hev_stv).and hev_seed
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev_all.and (eventually_ge_atTop 1))
  -- Choose final exponent `k` large enough that `n ≤ mLen n` for all `n < n₀`
  let k : ℕ := max k₀ (Nat.log 2 n₀ + 1)
  have hk_pos : 0 < k := lt_of_lt_of_le hk₀_pos (le_max_left _ _)
  let mLen (n : ℕ) : ℕ := (lamFn n) ^ k
  have hmLen_ge (n : ℕ) : mLen₀ n ≤ mLen n :=
    Nat.pow_le_pow_right (by dsimp [lamFn]; omega) (le_max_left _ _)
  have hn_le_mLen_of_lt {n : ℕ} (hlt : n < n₀) : n ≤ mLen n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact Nat.zero_le _
    · have h2lam : 2 ≤ lamFn n := by
        have : 1 ≤ Nat.log 2 (n + 2) :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
        dsimp [lamFn]; omega
      have hlt2 : n₀ < 2 ^ (Nat.log 2 n₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n₀
      have hpow1 : 2 ^ (Nat.log 2 n₀ + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have hpow2 : 2 ^ k ≤ mLen n := Nat.pow_le_pow_left h2lam k
      omega
  -- Define `G` using the padded STV-RS program with `P = 2 ^ s.length`
  let G : ℕ → List Bool → List Bool := fun n s => subexpPRGPadded e n₀ gA ((n, s), 2 ^ s.length)
  refine ⟨k, hk_pos, G, ?_, ?_, ?_⟩
  · -- 1) Output length: `(G n s).length = n` whenever `s.length = mLen n`
    intro n s hs_len
    dsimp only [G, subexpPRGPadded]
    by_cases hlt : n < n₀
    · rw [ite_eq_left hlt, List.length_take, Nat.min_eq_left hlt.le, hs_len,
        Nat.min_eq_left (hn_le_mLen_of_lt hlt)]
    · rw [ite_eq_right hlt]
      have hge : n₀ ≤ n := by omega
      obtain ⟨⟨⟨_, _⟩, _, _, hn_lt_m₀, _⟩, _⟩ := hn₀ n hge
      have hn_lt_m : n < 2 ^ mLen n :=
        hn_lt_m₀.trans_le (Nat.pow_le_pow_right (by norm_num) (hmLen_ge n))
      have hmin : min n (2 ^ s.length) = n := Nat.min_eq_left (by rw [hs_len]; exact hn_lt_m.le)
      split_ifs
      · rw [List.length_replicate, hmin]
      · rw [subexpPRGMain, List.length_map, List.length_range, hmin]
  · -- 2) Runtime & space `≤ 2 ^ (c * (mLen n + 1))` via `exists_computableInO_pad`
    have hpad := computableInPolyTime_subexpPRGPadded e n₀ hgAO
    have hν : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
        (encPair encNat encBits) encUnary :=
      length_bits.comp (snd encNat encBits)
    obtain ⟨C, D, hO⟩ := hpad.exists_computableInO_pad hν
    obtain ⟨K, hcomp, _⟩ := hO
    let c : ℕ := 3 * D + K + C + 4
    refine ⟨c, _, _, hcomp, fun n s hs_len => ?_⟩
    have hs_m : s.length = mLen n := hs_len
    have hsz : (encNat n).length ≤ mLen n + 1 := by
      have hbits : (encNat n).length = n.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      rw [hbits]
      have hsize : n.size ≤ Nat.log 2 (n + 2) + 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · rw [Nat.size_le]
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
          omega
      have hlm : lamFn n ≤ mLen n := Nat.le_self_pow hk_pos.ne' _
      dsimp [lamFn] at hlm; omega
    have hpair_len : (encPair encNat encBits (n, s)).length + 1 ≤ 4 * 2 ^ mLen n := by
      have hlen_eq : (encPair encNat encBits (n, s)).length =
          2 * (encNat n).length + 1 + s.length := by
        simp [encPair_apply, length_frame, encBits_apply]
      rw [hlen_eq, hs_m]
      have hpow : mLen n + 1 ≤ 2 ^ mLen n := Nat.succ_le_of_lt Nat.lt_two_pow_self
      omega
    have h4D : (4 * 2 ^ mLen n) ^ D = 2 ^ (2 * D + D * mLen n) := by
      rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, ← pow_add,
        mul_comm (mLen n) D]
    have hKC : K * C + K ≤ 2 ^ (K + C + 2) := by
      have hK : K + 1 ≤ 2 ^ (K + 1) := Nat.lt_two_pow_self.le
      have hC : C + 1 ≤ 2 ^ (C + 1) := Nat.lt_two_pow_self.le
      have hprod : (K + 1) * (C + 1) ≤ 2 ^ (K + 1) * 2 ^ (C + 1) := Nat.mul_le_mul hK hC
      rw [← pow_add] at hprod
      have heq : K + 1 + (C + 1) = K + C + 2 := by omega
      rw [heq] at hprod
      nlinarith
    have hbound :
        K * (C * 2 ^ (D * mLen n) * ((encPair encNat encBits (n, s)).length + 1) ^ D + 1) ≤
          2 ^ (c * (mLen n + 1)) := by
      have hpow1 : ((encPair encNat encBits (n, s)).length + 1) ^ D ≤ 2 ^ (2 * D + D * mLen n) :=
        (Nat.pow_le_pow_left hpair_len D).trans_eq h4D
      have hpos2 : 1 ≤ 2 ^ (D * mLen n) * 2 ^ (2 * D + D * mLen n) :=
        Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      calc K * (C * 2 ^ (D * mLen n) * ((encPair encNat encBits (n, s)).length + 1) ^ D + 1)
          ≤ K * (C * 2 ^ (D * mLen n) * 2 ^ (2 * D + D * mLen n) + 1) := by gcongr
        _ = K * C * (2 ^ (D * mLen n) * 2 ^ (2 * D + D * mLen n)) + K := by ring
        _ ≤ (K * C + K) * (2 ^ (D * mLen n) * 2 ^ (2 * D + D * mLen n)) := by nlinarith
        _ ≤ 2 ^ (K + C + 2) * (2 ^ (D * mLen n) * 2 ^ (2 * D + D * mLen n)) :=
            Nat.mul_le_mul_right _ hKC
        _ = 2 ^ (K + C + 2 + D * mLen n + (2 * D + D * mLen n)) := by
            rw [← pow_add, ← pow_add, ← add_assoc]
        _ ≤ 2 ^ (c * (mLen n + 1)) := Nat.pow_le_pow_right (by norm_num) (by
            dsimp [c]; nlinarith)
    have hbound' :
        K * (C * 2 ^ (D * s.length) * ((encPair encNat encBits (n, s)).length + 1) ^ D + 1) ≤
          2 ^ (c * (mLen n + 1)) := by
      rwa [hs_len]
    exact ⟨hbound', hbound'⟩
  · -- 3) Pseudorandomness: `(1 / n)`-fools every size-`n` circuit for ALL `n`
    intro n C hCsize
    by_cases hlt : n < n₀
    · -- For `n < n₀`, `G n` outputs the `n`-bit prefix of `y`, which is exactly uniform
      have hnm : n ≤ mLen n := hn_le_mLen_of_lt hlt
      have hpref (y : BitString (mLen n)) :
          BitString.ofList n (G n (List.ofFn y)) = fun i : Fin n => y (Fin.castLE hnm i) := by
        funext i
        dsimp only [G, subexpPRGPadded, BitString.ofList]
        rw [ite_eq_left hlt, Nat.min_eq_left hlt.le]
        have hlen : ((List.ofFn y).take n).length = n := by
          rw [List.length_take, List.length_ofFn, Nat.min_eq_left hnm]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt),
          Option.getD_some, List.getElem_take, List.getElem_ofFn]
        rfl
      have heq_card :
          (#(univ.filter fun y : BitString (mLen n) =>
              C.eval interpretation (BitString.ofList n (G n (List.ofFn y))) 0 = true) : ℝ) /
              2 ^ mLen n =
            (#(univ.filter fun x : BitString n => C.eval interpretation x 0 = true) : ℝ) /
              2 ^ n := by
        have hflt :
            (univ.filter fun y : BitString (mLen n) =>
                C.eval interpretation (BitString.ofList n (G n (List.ofFn y))) 0 = true) =
              univ.filter fun y : BitString (mLen n) =>
                C.eval interpretation (fun i : Fin n => y (Fin.castLE hnm i)) 0 = true := by
          ext y; simp [hpref y]
        rw [hflt]
        exact card_filter_prefix_div hnm (fun x => C.eval interpretation x 0 = true)
      rw [heq_card, sub_self, abs_zero]
      positivity
    · -- For `n ≥ n₀`, apply STV amplification + Nisan–Wigderson fooling
      have hn : n₀ ≤ n := by omega
      obtain ⟨⟨⟨hhard_n, hstv_n⟩, hlam4, hsq_n₀, hn_lt_m₀, hnw_n⟩, hn1⟩ := hn₀ n hn
      have hsq_n : (2 * max (NFn n) 2) ^ 2 ≤ mLen n := hsq_n₀.trans (hmLen_ge n)
      have hn_lt_m : n < 2 ^ mLen n :=
        hn_lt_m₀.trans_le (Nat.pow_le_pow_right (by norm_num) (hmLen_ge n))
      set lam := lamFn n
      set b := bFn n
      set M := MFn n
      set N := NFn n
      set p := leastPrimeGe N
      obtain ⟨hp_prime, hNp, hp_le⟩ := leastPrimeGe_spec N
      have hpm : p * p ≤ mLen n := by
        calc p * p = p ^ 2 := by ring
          _ ≤ (2 * max N 2) ^ 2 := Nat.pow_le_pow_left hp_le 2
          _ ≤ mLen n := hsq_n
      have hnp : n ≤ p ^ (lam + 1) := by
        have h2p : 2 ≤ p := hp_prime.two_le
        have hn_lt : n < 2 ^ lam := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
          dsimp [lam, lamFn]; omega
        calc n ≤ 2 ^ lam := hn_lt.le
          _ ≤ 2 ^ (lam + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ p ^ (lam + 1) := Nat.pow_le_pow_left h2p (lam + 1)
      have hblock : blockLength M N = b := by
        dsimp [blockLength, N, NFn]
        rw [mul_comm, Nat.mul_div_cancel _ (by positivity)]
      have havg : IsAverageCaseHard (encodedSlice ALang M N) (2 ^ (4 * lam)) := by
        have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by dsimp [b, bFn, lam, lamFn]; omega)
        have hb1 : 1 ≤ b := by dsimp [b, bFn, lam, lamFn]; omega
        have hb1' : 1 ≤ blockLength M N := hblock.symm ▸ hb1
        have hstv' : (2 ^ 27 * M ^ 3 + 4608 * M + 128) * blockLength M N ^ 6 ≤
            2 ^ (blockLength M N / 4) := hblock.symm ▸ hstv_n
        have hσ' : 50 * (4 * lam) ≤ blockLength M N + 1 := by
          rw [hblock]; dsimp [b, bFn]; omega
        have hhard' : 2 ^ (40 * blockLength M N) ≤
            complexity interpretation (single (ALang.slice (M * blockLength M N))) :=
          hblock.symm ▸ hhard_n
        exact isAverageCaseHard_encodedSlice_of hM1 hb1' hstv' hσ' hhard'
      -- Identify `BitString.ofList n (G n (List.ofFn s))` with the NW generator of `rsNWDesign`
      let D := rsNWDesign hp_prime hNp hnp hpm
      have hG_eq (s : BitString (mLen n)) :
          BitString.ofList n (G n (List.ofFn s)) =
            generator D (encodedSlice ALang M N) s := by
        have hN_le_m : N ≤ mLen n := by
          have h1 : 1 ≤ p := hp_prime.one_le
          calc N ≤ p := hNp
            _ ≤ p * p := Nat.le_mul_of_pos_right p h1
            _ ≤ mLen n := hpm
        have hM_le_m : M ≤ mLen n := by
          have hb1 : 1 ≤ b := by dsimp [b, bFn, lam, lamFn]; omega
          have : M ≤ N := by dsimp [N, NFn]; nlinarith
          exact this.trans hN_le_m
        have hlogP : Nat.log 2 (2 ^ (List.ofFn s).length) = mLen n := by
          rw [List.length_ofFn, Nat.log_pow one_lt_two]
        have hM_cap : min M (mLen n) = M := Nat.min_eq_left hM_le_m
        have hb_cap : min b (mLen n / (4 * (M + 1))) = b := by
          refine Nat.min_eq_left ?_
          rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
          exact hN_le_m
        have hmin_n : min n (2 ^ (List.ofFn s).length) = n := by
          rw [List.length_ofFn]; exact Nat.min_eq_left hn_lt_m.le
        have hb_ne0 : b ≠ 0 := by dsimp [b, bFn, lam, lamFn]; omega
        have hG_eval : G n (List.ofFn s) =
            (List.range n).map fun i =>
              let y := rsBlock p N (lam + 1) i (List.ofFn s)
              traceBit ((y.drop (M * (4 * b))).take (4 * b))
                (ldeVal (fieldTable (4 * b)) (4 * b) b M (BitString.enumList b)
                  ((BitString.enumList (M * b)).filter fun z => gA (z.take (M * b)))
                  ((List.range M).map fun j => (y.drop (j * (4 * b))).take (4 * b))) := by
          dsimp only [G, subexpPRGPadded]
          rw [ite_eq_right (by omega : ¬ n < n₀), hlogP]
          have hM_eq : min ((40 * (200 * (Nat.log 2 (n + 2) + 1))) ^ e) (mLen n) = M := hM_cap
          have hb_eq : min (200 * (Nat.log 2 (n + 2) + 1)) (mLen n / (4 * (M + 1))) = b := hb_cap
          change (if min (200 * (Nat.log 2 (n + 2) + 1))
                (mLen n / (4 * (min ((40 * (200 * (Nat.log 2 (n + 2) + 1))) ^ e) (mLen n) + 1))) = 0
              then _ else _) = _
          rw [hM_eq, hb_eq, ite_eq_right hb_ne0, hmin_n]
          dsimp only [subexpPRGMain, subexpPRGBit]
        funext i
        dsimp only [BitString.ofList]
        rw [hG_eval, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact i.isLt),
          Option.getD_some, List.getElem_map, List.getElem_range]
        set y := rsBlock p N (lam + 1) i.val (List.ofFn s)
        have hy_eq : y = List.ofFn (D.restrict i s) :=
          (ofFn_restrict_rsNWDesign hp_prime hNp hnp hpm i s).symm
        have hy_len : y.length = N := by rw [hy_eq, List.length_ofFn]
        have hprog :
            traceBit ((y.drop (M * (4 * b))).take (4 * b))
              (ldeVal (fieldTable (4 * b)) (4 * b) b M (BitString.enumList b)
                ((BitString.enumList (M * b)).filter fun z => gA (z.take (M * b)))
                ((List.range M).map fun j => (y.drop (j * (4 * b))).take (4 * b))) =
              encodedProgram M gA y y.length := by
          rw [encodedProgram, encodedProgramAt, hy_len, hblock, ite_eq_right hb_ne0]
        rw [hprog, encodedProgram_eq hgALang M y, generator_apply]
        exact encodedSlice_eq_of_eq_ofFn ALang M N hy_eq
      let test : BooleanFunction n := fun r => (C.eval interpretation r) 0
      have htest_comp : complexity interpretation (single test) ≤ n := by
        refine (complexity_le_of_computes C (fun r => by funext j; fin_cases j; rfl)).trans hCsize
      have hnw_eps : (n : ℝ) < (1 / (n : ℝ)) * ((2 ^ (4 * lam) : ℕ) : ℝ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        rw [one_div_mul_eq_div, lt_div_iff₀ hn_pos]
        have hlt_nat : n * n < 2 ^ (4 * lam) := by
          have hn_lt : n < 2 ^ lam := by
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
            dsimp [lam, lamFn]; omega
          calc n * n < 2 ^ lam * 2 ^ lam := Nat.mul_lt_mul'' hn_lt hn_lt
            _ = 2 ^ (2 * lam) := by rw [← pow_add, two_mul]
            _ ≤ 2 ^ (4 * lam) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hlt_nat
      have hfool := abs_card_div_sub_card_div_lt D havg (S := n) (ε := 1 / (n : ℝ))
        (by simpa [Nat.add_sub_cancel] using hnw_n) hnw_eps test htest_comp
      have hcard_eq :
          #{s : BitString (mLen n) |
            (C.eval interpretation (BitString.ofList n (G n (List.ofFn s)))) 0 = true} =
          #{s : BitString (mLen n) | test (generator D (encodedSlice ALang M N) s) = true} := by
        congr 1; ext s; simp [test, hG_eq s]
      rw [hcard_eq, abs_sub_comm]
      exact hfool.le

end Papers.arxiv_1001_0117
