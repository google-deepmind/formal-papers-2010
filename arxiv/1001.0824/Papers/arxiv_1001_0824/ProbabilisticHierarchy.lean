module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelesh Khanna Surender Baswana,
   "Approximate Shortest Paths Avoiding a Failed Vertex: Optimal Size Data Structures for
   Unweighted Graph", arXiv:1001.0824, https://arxiv.org/abs/1001.0824. Original paper copyright
   (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0824.TruncatedBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 1): Probabilistic Thorup–Zwick Hierarchy under Single-Vertex Failure

This module formalizes the probabilistic hierarchy existence lemma (`exists_good_hierarchy`,
`main.tex:690-702, 839-846`) of Khanna and Baswana (`arXiv:1001.0824`): using independent
Bernoulli product distributions (`Cslib.Probability.PMF.pi` and
`Cslib.Probability.PMF.toReal_true_add_toReal_false`), it proves
the deterministic existence of a $k'$-level hierarchy
$A_0 = V \supseteq A_1 \supseteq \dots \supseteq A_{k'-1} \supseteq A_{k'} = \emptyset$
satisfying simultaneous bounds on $|A_{k'-1}|$ and on every static and avoiding Thorup–Zwick
ball $Ball(v, A_i, A_{i+1})$, $Ball^x(v, A_i, A_{i+1})$ for all $i < k' - 1$.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

section ProbabilisticHierarchy

variable {V : Type*}

/-- Elementary bound $e \le 4$. -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  rw [Real.exp_neg, ← one_div] at h1
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have := (one_div_le_one_div (by norm_num : (0 : ℝ) < 2) hpos).mp h1
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
  rw [hsq]
  nlinarith

/-- Elementary bound $e^y \le 1 + 2y$ for $0 \le y \le 1/2$. -/
theorem exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h1 : 1 - y ≤ Real.exp (-y) := by
    have := Real.add_one_le_exp (-y)
    linarith
  have hpos1 : 0 < 1 - y := by linarith
  have hpos2 : 0 < Real.exp y := Real.exp_pos y
  rw [Real.exp_neg, ← one_div] at h1
  have hinv : Real.exp y ≤ 1 / (1 - y) := by
    rw [le_div_iff₀ hpos1]
    have := (le_div_iff₀ hpos2).mp h1
    linarith
  have hquad : 1 / (1 - y) ≤ 1 + 2 * y := by
    rw [div_le_iff₀ hpos1]
    nlinarith
  exact hinv.trans hquad

/-- Existence of a subset of size `m` minimizing `f` inside a finite set `S` (`m ≤ S.card`). -/
private theorem exists_min_subset [DecidableEq V] {S : Finset V} (f : V → ℕ∞) {m : ℕ}
    (hm : m ≤ S.card) :
    ∃ L ⊆ S, L.card = m ∧ ∀ w ∈ L, ∀ w' ∈ S \ L, f w ≤ f w' := by
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset S, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ m ih =>
    obtain ⟨L, hLS, hLcard, hLmin⟩ := ih (Nat.le_of_succ_le hm)
    have hrem_ne : (S \ L).Nonempty := by
      have hcard : (S \ L).card = S.card - L.card := Finset.card_sdiff_of_subset hLS
      exact Finset.card_pos.mp (by omega)
    obtain ⟨a, ha_mem, ha_min⟩ := (S \ L).exists_min_image f hrem_ne
    have haS : a ∈ S := (Finset.mem_sdiff.mp ha_mem).1
    have haL : a ∉ L := (Finset.mem_sdiff.mp ha_mem).2
    refine ⟨insert a L, Finset.insert_subset_iff.mpr ⟨haS, hLS⟩,
      by rw [Finset.card_insert_of_notMem haL, hLcard], fun w hw w' hw' ↦ ?_⟩
    have hw'_sdiff : w' ∈ S \ L := by
      obtain ⟨hw'S, hw'ins⟩ := Finset.mem_sdiff.mp hw'
      exact Finset.mem_sdiff.mpr ⟨hw'S, fun h ↦ hw'ins (Finset.mem_insert_of_mem h)⟩
    rcases Finset.mem_insert.mp hw with rfl | hwL
    · exact ha_min w' hw'_sdiff
    · exact hLmin w hwL w' hw'_sdiff

/-- Bernoulli PMF on `Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
private def coinPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ bif b then (p : ℝ≥0∞) else ((1 - p : NNReal) : ℝ≥0∞), by
    convert hasSum_fintype (fun b : Bool ↦ bif b then (p : ℝ≥0∞) else ((1 - p : NNReal) : ℝ≥0∞))
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    norm_cast
    exact (add_tsub_cancel_of_le hp).symm⟩

/-- Product-Bernoulli probability that every vertex in `L` draws `false` equals `(1 - p)^|L|`. -/
private theorem sum_rowPMF_all_false [Fintype V] [DecidableEq V] {p : NNReal} (hp : p ≤ 1)
    (L : Finset V) :
    let coin : PMF Bool := coinPMF p hp
    let rowPMF : PMF (V → Bool) := Cslib.Probability.PMF.pi (fun _ : V ↦ coin)
    ∑ r : V → Bool, (rowPMF r).toReal * (if ∀ w ∈ L, r w = false then 1 else 0) =
      (1 - (p : ℝ)) ^ L.card := by
  intro coin rowPMF
  have hcoin_false : (coin false).toReal = 1 - (p : ℝ) := by
    let q : NNReal := 1 - p
    have hq : (q : ℝ≥0∞).toReal = (q : ℝ) := by simp
    change (q : ℝ≥0∞).toReal = 1 - (p : ℝ)
    rw [hq]
    exact NNReal.coe_sub hp
  have hcoin_sum : (coin true).toReal + (coin false).toReal = 1 :=
    Cslib.Probability.PMF.toReal_true_add_toReal_false coin
  have hrew : ∀ r : V → Bool,
      (rowPMF r).toReal * (if ∀ w ∈ L, r w = false then 1 else 0) =
      ∏ v : V, (if v ∈ L then (if r v = false then (coin false).toReal else 0)
        else (coin (r v)).toReal) := by
    intro r
    have hpi : (rowPMF r).toReal = ∏ v : V, (coin (r v)).toReal := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [hpi]
    by_cases hall : ∀ w ∈ L, r w = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), mul_one]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      split_ifs with hvL hrv
      · rw [hrv]
      · exact (hrv (hall v hvL)).elim
      · rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), mul_zero]
      push Not at hall
      obtain ⟨w, hwL, hrw⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
      simp [hwL, hrw]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun v b ↦
    if v ∈ L then (if b = false then (coin false).toReal else 0) else (coin b).toReal)]
  have hfactor : ∀ v : V,
      ∑ b : Bool, (if v ∈ L then (if b = false then (coin false).toReal else 0)
        else (coin b).toReal) = if v ∈ L then (1 - (p : ℝ)) else 1 := by
    intro v
    rw [Fintype.sum_bool]
    by_cases hvL : v ∈ L
    · simp [hvL, hcoin_false]
    · simp [hvL, hcoin_sum]
  simp_rw [hfactor]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Product-Bernoulli probability that a single vertex `v` draws `true` equals `p`. -/
private theorem sum_rowPMF_single_true [Fintype V] [DecidableEq V] {p : NNReal} (hp : p ≤ 1)
    (v₀ : V) :
    let coin : PMF Bool := coinPMF p hp
    let rowPMF : PMF (V → Bool) := Cslib.Probability.PMF.pi (fun _ : V ↦ coin)
    ∑ r : V → Bool, (rowPMF r).toReal * (if r v₀ = true then 1 else 0) = (p : ℝ) := by
  intro coin rowPMF
  have hcoin_true : (coin true).toReal = (p : ℝ) := by
    change ((p : ℝ≥0∞)).toReal = (p : ℝ)
    simp
  have hcoin_sum : (coin true).toReal + (coin false).toReal = 1 :=
    Cslib.Probability.PMF.toReal_true_add_toReal_false coin
  have hrew : ∀ r : V → Bool,
      (rowPMF r).toReal * (if r v₀ = true then 1 else 0) =
      ∏ v : V, (if v = v₀ then (if r v = true then (coin true).toReal else 0)
        else (coin (r v)).toReal) := by
    intro r
    have hpi : (rowPMF r).toReal = ∏ v : V, (coin (r v)).toReal := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [hpi]
    by_cases h0 : r v₀ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), mul_one]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      split_ifs with hv hrv
      · rw [hrv]
      · subst hv; exact (hrv h0).elim
      · rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), mul_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp [h0]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun v b ↦
    if v = v₀ then (if b = true then (coin true).toReal else 0) else (coin b).toReal)]
  have hfactor : ∀ v : V,
      ∑ b : Bool, (if v = v₀ then (if b = true then (coin true).toReal else 0)
        else (coin b).toReal) = if v = v₀ then (p : ℝ) else 1 := by
    intro v
    rw [Fintype.sum_bool]
    by_cases hv : v = v₀
    · simp [hv, hcoin_true]
    · simp [hv, hcoin_sum]
  simp_rw [hfactor]
  simp

/-- Total mass of `rowPMF` in `ℝ` is `1`. -/
private theorem sum_rowPMF_eq_one [Fintype V] [DecidableEq V] {p : NNReal} (hp : p ≤ 1) :
    let coin : PMF Bool := coinPMF p hp
    let rowPMF : PMF (V → Bool) := Cslib.Probability.PMF.pi (fun _ : V ↦ coin)
    ∑ r : V → Bool, (rowPMF r).toReal = 1 := by
  intro coin rowPMF
  have h1 := sum_rowPMF_all_false (V := V) hp ∅
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte, mul_one,
    Finset.card_empty, pow_zero] at h1
  exact h1

/-- **Probabilistic hierarchy existence (`main.tex:690-702, 839-846`)**: Given a finite graph `G`
on `n ≥ 2` vertices and `2 ≤ k' ≤ ⌈ln n⌉ + 1`, there exists a hierarchy
$A_0 = V \supseteq A_1 \supseteq \dots \supseteq A_{k'-1} \supseteq A_{k'} = \emptyset$ such
that $|A_{k'-1}| \le 4 n^{1/k'}$ and every static and single-failure Thorup–Zwick ball at every
level $i < k' - 1$ has size at most $t = \lceil 5 n^{1/k'} (\ln n + 1) \rceil$. -/
theorem exists_good_hierarchy [Fintype V] (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    {k' : ℕ} (hk'2 : 2 ≤ k') (hk'log : k' ≤ Nat.ceil (Real.log (Fintype.card V : ℝ)) + 1) :
    let n : ℕ := Fintype.card V
    let t : ℕ := Nat.ceil (5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1))
    ∃ A : ℕ → Set V,
      A 0 = Set.univ ∧
      (∀ i, k' ≤ i → A i = ∅) ∧
      (∀ i, A (i + 1) ⊆ A i) ∧
      ((A (k' - 1)).ncard : ℝ) ≤ 4 * (n : ℝ) ^ (1 / (k' : ℝ)) ∧
      (∀ i < k' - 1, ∀ v : V, (tzBall G v (A i) (A (i + 1))).ncard ≤ t) ∧
      (∀ i < k' - 1, ∀ v x : V, (tzBallAvoid G x v (A i) (A (i + 1))).ncard ≤ t) := by
  classical
  intro n t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set pReal : ℝ := (n : ℝ) ^ (-(1 / (k' : ℝ)))
  have hp_pos : 0 < pReal := Real.rpow_pos_of_pos hn_pos _
  have hp_le1 : pReal ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (k' : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    rw [show pReal = ((n : ℝ) ^ (1 / (k' : ℝ)))⁻¹ by
      dsimp only [pReal]; exact Real.rpow_neg hn_pos.le _]
    exact inv_le_one_of_one_le₀ h1
  let p : NNReal := ⟨pReal, hp_pos.le⟩
  have hp1 : p ≤ 1 := by exact_mod_cast hp_le1
  let coin : PMF Bool := coinPMF p hp1
  let rowPMF : PMF (V → Bool) := Cslib.Probability.PMF.pi (fun _ : V ↦ coin)
  let hierPMF : PMF (Fin (k' - 1) → V → Bool) :=
    Cslib.Probability.PMF.pi (fun _ : Fin (k' - 1) ↦ rowPMF)
  let A_of : (Fin (k' - 1) → V → Bool) → ℕ → Set V := fun ω i ↦
    if i < k' then {v : V | ∀ j : Fin (k' - 1), j.1 < i → ω j v = true} else ∅
  have hA_basic : ∀ ω, A_of ω 0 = Set.univ ∧ (∀ i, k' ≤ i → A_of ω i = ∅) ∧
      (∀ i, A_of ω (i + 1) ⊆ A_of ω i) := by
    intro ω
    refine ⟨?_, ?_, ?_⟩
    · ext v; simp [A_of, show 0 < k' by omega]
    · intro i hi; simp [A_of, not_lt.mpr hi]
    · intro i v hv
      by_cases hi1 : i + 1 < k'
      · have hi : i < k' := by omega
        simp only [A_of, hi1, hi, ↓reduceIte, Set.mem_ofPred_eq] at hv ⊢
        exact fun j hj ↦ hv j (by omega)
      · simp [A_of, hi1] at hv
  have hrow1 : ∑ r : V → Bool, (rowPMF r).toReal = 1 := sum_rowPMF_eq_one hp1
  have hsum_hier_one : ∑ ω : Fin (k' - 1) → V → Bool, (hierPMF ω).toReal = 1 := by
    have hrew : ∀ ω : Fin (k' - 1) → V → Bool,
        (hierPMF ω).toReal = ∏ j : Fin (k' - 1), (rowPMF (ω j)).toReal := fun ω ↦ by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (_ : Fin (k' - 1)) (r : V → Bool) ↦ (rowPMF r).toReal)]
    simp [hrow1]
  -- (1) Markov bound on `|A_{k' - 1}|`: `Pr[|A_{k'-1}| > 4 n^(1/k')] ≤ 1 / 4`.
  have hprob_top :
      ∑ ω : Fin (k' - 1) → V → Bool,
        (hierPMF ω).toReal *
          (if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0) ≤
        1 / 4 := by
    have hE_v : ∀ v : V,
        ∑ ω : Fin (k' - 1) → V → Bool,
          (hierPMF ω).toReal * (if v ∈ A_of ω (k' - 1) then 1 else 0) = pReal ^ (k' - 1) := by
      intro v
      have hrew : ∀ ω : Fin (k' - 1) → V → Bool,
          (hierPMF ω).toReal * (if v ∈ A_of ω (k' - 1) then 1 else 0) =
          ∏ j : Fin (k' - 1), (rowPMF (ω j)).toReal * (if ω j v = true then 1 else 0) := by
        intro ω
        have hmem : v ∈ A_of ω (k' - 1) ↔ ∀ j : Fin (k' - 1), ω j v = true := by
          simp only [A_of, show k' - 1 < k' by omega, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨fun h j ↦ h j j.2, fun h j _ ↦ h j⟩
        have hpi : (hierPMF ω).toReal = ∏ j : Fin (k' - 1), (rowPMF (ω j)).toReal := by
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        rw [hpi, hmem]
        by_cases hall : ∀ j : Fin (k' - 1), ω j v = true
        · simp [hall]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), mul_zero]
          push Not at hall
          obtain ⟨j, hj⟩ := hall
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (_ : Fin (k' - 1)) (r : V → Bool) ↦
        (rowPMF r).toReal * (if r v = true then 1 else 0))]
      have hfac : ∑ r : V → Bool, (rowPMF r).toReal * (if r v = true then 1 else 0) = pReal :=
        sum_rowPMF_single_true hp1 v
      simp_rw [hfac]
      simp
    have hE_card :
        ∑ ω : Fin (k' - 1) → V → Bool, (hierPMF ω).toReal * ((A_of ω (k' - 1)).ncard : ℝ) =
          (n : ℝ) ^ (1 / (k' : ℝ)) := by
      have hcard : ∀ ω, ((A_of ω (k' - 1)).ncard : ℝ) =
          ∑ v : V, (if v ∈ A_of ω (k' - 1) then (1 : ℝ) else 0) := by
        intro ω
        rw [Set.ncard_eq_toFinset_card']
        have hflt : Finset.univ.filter (fun v : V ↦ v ∈ A_of ω (k' - 1)) =
            (A_of ω (k' - 1)).toFinset := by ext v; simp
        rw [← hflt, ← Finset.sum_boole]
      simp_rw [hcard, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hE_v]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpow : pReal ^ (k' - 1) = (n : ℝ) ^ (-((k' - 1 : ℕ) : ℝ) / (k' : ℝ)) := by
        dsimp only [pReal]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      rw [hpow]
      have hn1 : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => arg 1; rw [hn1]
      rw [← Real.rpow_add hn_pos]
      congr 1
      have hsub : ((k' - 1 : ℕ) : ℝ) = (k' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k'), Nat.cast_one]
      rw [hsub]
      field_simp [hk'_pos.ne']
      ring
    have hnrpow_pos : 0 < (n : ℝ) ^ (1 / (k' : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hmarkov : ∀ ω : Fin (k' - 1) → V → Bool,
        (hierPMF ω).toReal *
          (if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0) ≤
        (hierPMF ω).toReal * ((A_of ω (k' - 1)).ncard : ℝ) / (4 * (n : ℝ) ^ (1 / (k' : ℝ))) := by
      intro ω
      have hnn : 0 ≤ (hierPMF ω).toReal := ENNReal.toReal_nonneg
      split_ifs with hgt
      · rw [mul_one, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hgt.le hnn
      · rw [mul_zero]; positivity
    calc
      ∑ ω, (hierPMF ω).toReal *
          (if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0)
          ≤ ∑ ω, (hierPMF ω).toReal * ((A_of ω (k' - 1)).ncard : ℝ) /
              (4 * (n : ℝ) ^ (1 / (k' : ℝ))) := Finset.sum_le_sum fun ω _ ↦ hmarkov ω
      _ = (∑ ω, (hierPMF ω).toReal * ((A_of ω (k' - 1)).ncard : ℝ)) /
            (4 * (n : ℝ) ^ (1 / (k' : ℝ))) := by rw [Finset.sum_div]
      _ = 1 / 4 := by rw [hE_card]; field_simp [hnrpow_pos.ne']
  -- (2) Unified ball-size tail bound at level `j₀ : Fin (k' - 1)` for any `(f, g)`.
  have hprob_ball : ∀ (j₀ : Fin (k' - 1)) (f : V → ℕ∞) (g : Set V → ℕ∞),
      (∀ (B : Set V) (b : V), b ∈ B → g B ≤ f b) →
      ∑ ω : Fin (k' - 1) → V → Bool,
        (hierPMF ω).toReal *
          (if t < ({w ∈ A_of ω j₀.1 | f w < g (A_of ω (j₀.1 + 1))}).ncard
           then 1 else 0) ≤
        (1 - pReal) ^ t := by
    intro j₀ f g hg
    let J' := {j : Fin (k' - 1) // j ≠ j₀}
    let σ : (Fin (k' - 1) → V → Bool) ≃ (V → Bool) × (J' → V → Bool) :=
      { toFun := fun ω ↦ (ω j₀, fun j ↦ ω j.1)
        invFun := fun p j ↦ if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun ω ↦ by funext j; dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun ⟨r₀, rest⟩ ↦ Prod.ext (by simp) (by funext j; simp [j.2]) }
    have hpi_split : ∀ (r₀ : V → Bool) (rest : J' → V → Bool),
        (hierPMF (σ.symm (r₀, rest))).toReal =
          (rowPMF r₀).toReal * ∏ j : J', (rowPMF (rest j)).toReal := by
      intro r₀ rest
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      congr 1
      · simp [σ]
      · rw [Finset.prod_subtype (Finset.univ.erase j₀)
          (p := fun j : Fin (k' - 1) ↦ j ≠ j₀) (by simp)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [σ, j.2]
    have hA_indep : ∀ (r₀ : V → Bool) (rest : J' → V → Bool),
        A_of (σ.symm (r₀, rest)) j₀.1 =
          {v : V | ∀ j : J', j.1.1 < j₀.1 → rest j v = true} := by
      intro r₀ rest
      ext v
      simp only [A_of, show j₀.1 < k' by omega, ↓reduceIte, Set.mem_ofPred_eq]
      constructor
      · intro h j hj
        have := h j.1 hj
        simpa [σ, j.2] using this
      · intro h j hj
        have hne : j ≠ j₀ := fun heq ↦ by rw [heq] at hj; exact lt_irrefl _ hj
        simpa [σ, hne] using h ⟨j, hne⟩ hj
    have hA_next : ∀ (r₀ : V → Bool) (rest : J' → V → Bool),
        A_of (σ.symm (r₀, rest)) (j₀.1 + 1) =
          {v ∈ A_of (σ.symm (r₀, rest)) j₀.1 | r₀ v = true} := by
      intro r₀ rest
      ext v
      simp only [A_of, show j₀.1 + 1 < k' by omega, show j₀.1 < k' by omega, ↓reduceIte,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨fun j hj ↦ h j (by omega), ?_⟩
        have := h j₀ (Nat.lt_succ_self j₀.1)
        simpa [σ] using this
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjeq : j = j₀
        · subst hjeq; simpa [σ] using h2
        · have hlt : j.1 < j₀.1 := by
            have : j.1 ≠ j₀.1 := fun h ↦ hjeq (Fin.ext h)
            omega
          exact h1 j hlt
    rw [← Equiv.sum_comp σ.symm, Fintype.sum_prod_type_right]
    have hinner : ∀ rest : J' → V → Bool,
        ∑ r₀ : V → Bool, (rowPMF r₀).toReal *
          (if t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
            f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard then 1 else 0) ≤
          (1 - pReal) ^ t := by
      intro rest
      let Sset : Set V := {v : V | ∀ j : J', j.1.1 < j₀.1 → rest j v = true}
      let Sfin : Finset V := (Set.toFinite Sset).toFinset
      by_cases hcard : t ≤ Sfin.card
      · obtain ⟨L, hLS, hLcard, hLmin⟩ := exists_min_subset f hcard
        have hdom : ∀ r₀ : V → Bool,
            (if t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
              f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard then (1 : ℝ) else 0) ≤
            (if ∀ w ∈ L, r₀ w = false then 1 else 0) := by
          intro r₀
          split_ifs with hgt hall
          · exact le_rfl
          · exfalso
            push Not at hall
            obtain ⟨w₀, hw₀L, hrw₀⟩ := hall
            have hrw₀_t : r₀ w₀ = true := Bool.eq_true_of_not_eq_false hrw₀
            have hw₀_next : w₀ ∈ A_of (σ.symm (r₀, rest)) (j₀.1 + 1) := by
              rw [hA_next, hA_indep]
              exact ⟨(Set.toFinite Sset).mem_toFinset.mp (hLS hw₀L), hrw₀_t⟩
            have hsubL : {w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
                f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))} ⊆ (L : Set V) := by
              intro w' ⟨hw'A, hw'lt⟩
              by_contra hw'L
              have hw'S : w' ∈ Sfin := by
                rw [hA_indep] at hw'A
                exact (Set.toFinite Sset).mem_toFinset.mpr hw'A
              have hle1 : f w₀ ≤ f w' := hLmin w₀ hw₀L w' (Finset.mem_sdiff.mpr ⟨hw'S, hw'L⟩)
              have hle2 : g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1)) ≤ f w₀ :=
                hg _ w₀ hw₀_next
              exact not_lt_of_ge (hle2.trans hle1) hw'lt
            have hle_t : ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
                f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard ≤ t := by
              have h1 := Set.ncard_le_ncard hsubL (Set.toFinite _)
              rwa [Set.ncard_coe_finset, hLcard] at h1
            omega
          · norm_num
          · exact le_rfl
        calc
          ∑ r₀ : V → Bool, (rowPMF r₀).toReal *
              (if t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
                f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard then 1 else 0)
              ≤ ∑ r₀ : V → Bool, (rowPMF r₀).toReal *
                  (if ∀ w ∈ L, r₀ w = false then 1 else 0) :=
                Finset.sum_le_sum fun r₀ _ ↦
                  mul_le_mul_of_nonneg_left (hdom r₀) ENNReal.toReal_nonneg
          _ = (1 - pReal) ^ t := by
                have := sum_rowPMF_all_false hp1 L
                rwa [hLcard] at this
      · have hzero : ∀ r₀ : V → Bool,
            ¬ (t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
              f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard) := by
          intro r₀ hgt
          have hsub : {w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
              f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))} ⊆ Sset := by
            intro w hw; rw [hA_indep] at hw; exact hw.1
          have hle := Set.ncard_le_ncard hsub (Set.toFinite Sset)
          have hS_eq : Sset.ncard = Sfin.card := Set.ncard_eq_toFinset_card Sset (Set.toFinite Sset)
          omega
        have hsum0 : ∑ r₀ : V → Bool, (rowPMF r₀).toReal *
            (if t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
              f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r₀ _ ↦ by simp [hzero r₀]
        rw [hsum0]
        exact pow_nonneg (by linarith) t
    have hrest_sum : ∑ rest : J' → V → Bool, ∏ j : J', (rowPMF (rest j)).toReal = 1 := by
      rw [← Fintype.prod_sum (fun (_ : J') (r : V → Bool) ↦ (rowPMF r).toReal)]
      simp [hrow1]
    calc
      ∑ rest : J' → V → Bool, ∑ r₀ : V → Bool,
          (hierPMF (σ.symm (r₀, rest))).toReal *
            (if t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
              f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard then 1 else 0)
          = ∑ rest : J' → V → Bool, (∏ j : J', (rowPMF (rest j)).toReal) *
              ∑ r₀ : V → Bool, (rowPMF r₀).toReal *
                (if t < ({w ∈ A_of (σ.symm (r₀, rest)) j₀.1 |
                  f w < g (A_of (σ.symm (r₀, rest)) (j₀.1 + 1))}).ncard
                  then 1 else 0) := by
            refine Finset.sum_congr rfl fun rest _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
            rw [hpi_split]; ring
      _ ≤ ∑ rest : J' → V → Bool, (∏ j : J', (rowPMF (rest j)).toReal) * (1 - pReal) ^ t := by
            refine Finset.sum_le_sum fun rest _ ↦ mul_le_mul_of_nonneg_left (hinner rest)
              (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      _ = (1 - pReal) ^ t := by rw [← Finset.sum_mul, hrest_sum, one_mul]
  -- (3) Numerical bound on `(1 - pReal)^t`: `(1 - pReal)^t ≤ 1 / (n ^ 5)`.
  have htail_le : (1 - pReal) ^ t ≤ 1 / ((n : ℝ) ^ 5) := by
    have h1 : 1 - pReal ≤ Real.exp (-pReal) := by
      have := Real.add_one_le_exp (-pReal); linarith
    have hpow : (1 - pReal) ^ t ≤ (Real.exp (-pReal)) ^ t :=
      pow_le_pow_left₀ (by linarith) h1 t
    rw [← Real.exp_nat_mul] at hpow
    have ht_ge : 5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1) ≤ (t : ℝ) :=
      Nat.le_ceil _
    have hp_mul : pReal * (n : ℝ) ^ (1 / (k' : ℝ)) = 1 := by
      dsimp only [pReal]
      rw [← Real.rpow_add hn_pos]
      simp
    have hpt_ge : 5 * Real.log (n : ℝ) ≤ (t : ℝ) * pReal := by
      have hmul := mul_le_mul_of_nonneg_right ht_ge hp_pos.le
      have heq : 5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1) * pReal =
          5 * (Real.log (n : ℝ) + 1) := by
        calc
          5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1) * pReal
              = 5 * (pReal * (n : ℝ) ^ (1 / (k' : ℝ))) * (Real.log (n : ℝ) + 1) := by ring
          _ = 5 * (Real.log (n : ℝ) + 1) := by rw [hp_mul, mul_one]
      linarith
    have hexp_le : Real.exp ((t : ℝ) * -pReal) ≤ Real.exp (-(5 * Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_n5 : Real.exp (-(5 * Real.log (n : ℝ))) = 1 / ((n : ℝ) ^ 5) := by
      rw [Real.exp_neg, ← one_div,
        show 5 * Real.log (n : ℝ) = ((5 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hn_pos 5)]
    exact hpow.trans (hexp_le.trans (le_of_eq hexp_n5))
  -- (4) Union bound: total probability of any bad event is strictly `< 1`.
  let Bad (ω : Fin (k' - 1) → V → Bool) : Prop :=
    4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) ∨
    (∃ j₀ : Fin (k' - 1), ∃ v : V, t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard) ∨
    (∃ j₀ : Fin (k' - 1), ∃ v x : V,
      t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard)
  have hbad_ind : ∀ ω,
      (if Bad ω then (1 : ℝ) else 0) ≤
        (if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0) +
        (∑ j₀ : Fin (k' - 1), ∑ v : V,
          if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) +
        (∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ x : V,
          if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) := by
    intro ω
    have hnn1 : (0 : ℝ) ≤ if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ)
        then 1 else 0 := by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ ∑ j₀ : Fin (k' - 1), ∑ v : V,
        if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hnn3 : (0 : ℝ) ≤ ∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ x : V,
        if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hB : Bad ω
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      rcases hB with h1 | ⟨j₀, v, h2⟩ | ⟨j₀, v, x, h3⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; linarith
      · have hle2 : (1 : ℝ) ≤ ∑ j : Fin (k' - 1), ∑ v' : V,
            if t < (tzBall G v' (A_of ω j.1) (A_of ω (j.1 + 1))).ncard then (1 : ℝ) else 0 := by
          have hv_le := Finset.single_le_sum
            (f := fun v' : V ↦ if t < (tzBall G v' (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard
              then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ v)
          have hj_le := Finset.single_le_sum (f := fun j : Fin (k' - 1) ↦ ∑ v' : V,
              if t < (tzBall G v' (A_of ω j.1) (A_of ω (j.1 + 1))).ncard then (1 : ℝ) else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j₀)
          rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hv_le
          exact hv_le.trans hj_le
        linarith
      · have hle3 : (1 : ℝ) ≤ ∑ j : Fin (k' - 1), ∑ v' : V, ∑ x' : V,
            if t < (tzBallAvoid G x' v' (A_of ω j.1) (A_of ω (j.1 + 1))).ncard
            then (1 : ℝ) else 0 := by
          have hx_le := Finset.single_le_sum
            (f := fun x' : V ↦ if t < (tzBallAvoid G x' v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard
              then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ x)
          have hv_le := Finset.single_le_sum (f := fun v' : V ↦ ∑ x' : V,
              if t < (tzBallAvoid G x' v' (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard
              then (1 : ℝ) else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ v)
          have hj_le := Finset.single_le_sum (f := fun j : Fin (k' - 1) ↦ ∑ v' : V, ∑ x' : V,
              if t < (tzBallAvoid G x' v' (A_of ω j.1) (A_of ω (j.1 + 1))).ncard
              then (1 : ℝ) else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j₀)
          rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hx_le
          exact hx_le.trans (hv_le.trans hj_le)
        linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)]; linarith
  have hsum_bad_lt_one : ∑ ω, (hierPMF ω).toReal * (if Bad ω then (1 : ℝ) else 0) < 1 := by
    have hstep1 : ∑ ω, (hierPMF ω).toReal * (if Bad ω then (1 : ℝ) else 0) ≤
        (∑ ω, (hierPMF ω).toReal *
          (if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0)) +
        (∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ ω, (hierPMF ω).toReal *
          (if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0)) +
        (∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ x : V, ∑ ω, (hierPMF ω).toReal *
          (if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0)) := by
      calc
        ∑ ω, (hierPMF ω).toReal * (if Bad ω then (1 : ℝ) else 0)
            ≤ ∑ ω, (hierPMF ω).toReal *
                ((if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0) +
                (∑ j₀ : Fin (k' - 1), ∑ v : V,
                  if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) +
                (∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ x : V,
                  if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard
                  then 1 else 0)) :=
              Finset.sum_le_sum fun ω _ ↦
                mul_le_mul_of_nonneg_left (hbad_ind ω) ENNReal.toReal_nonneg
        _ = (∑ ω, (hierPMF ω).toReal *
              (if 4 * (n : ℝ) ^ (1 / (k' : ℝ)) < ((A_of ω (k' - 1)).ncard : ℝ) then 1 else 0)) +
            (∑ ω, ∑ j₀ : Fin (k' - 1), ∑ v : V, (hierPMF ω).toReal *
              (if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0)) +
            (∑ ω, ∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ x : V, (hierPMF ω).toReal *
              (if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard
              then 1 else 0)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := by
              congr 1
              · congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    have hstat_sum : ∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ ω, (hierPMF ω).toReal *
        (if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) ≤
        ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) := by
      have hterm : ∀ (j₀ : Fin (k' - 1)) (v : V), ∑ ω, (hierPMF ω).toReal *
          (if t < (tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) ≤
          1 / (n : ℝ) ^ 5 := fun j₀ v ↦ by
        have heq : ∀ ω, tzBall G v (A_of ω j₀.1) (A_of ω (j₀.1 + 1)) =
            {w ∈ A_of ω j₀.1 | G.edist v w < edistToSet G v (A_of ω (j₀.1 + 1))} := fun ω ↦
          Set.ext fun w ↦ mem_tzBall_iff
        simp_rw [heq]
        exact (hprob_ball j₀ (G.edist v) (edistToSet G v)
          (fun _ _ hb ↦ edistToSet_le_of_mem hb)).trans htail_le
      calc
        _ ≤ ∑ _j₀ : Fin (k' - 1), ∑ _v : V, (1 / (n : ℝ) ^ 5) :=
            Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun v _ ↦ hterm j₀ v
        _ = ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) := by
            simp [Finset.sum_const, nsmul_eq_mul, n]; ring
    have hav_sum : ∑ j₀ : Fin (k' - 1), ∑ v : V, ∑ x : V, ∑ ω, (hierPMF ω).toReal *
        (if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) ≤
        ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) := by
      have hterm : ∀ (j₀ : Fin (k' - 1)) (v x : V), ∑ ω, (hierPMF ω).toReal *
          (if t < (tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1))).ncard then 1 else 0) ≤
          1 / (n : ℝ) ^ 5 := fun j₀ v x ↦ by
        have heq : ∀ ω, tzBallAvoid G x v (A_of ω j₀.1) (A_of ω (j₀.1 + 1)) =
            {w ∈ A_of ω j₀.1 |
              edistAvoid G x v w < edistAvoidToSet G x v (A_of ω (j₀.1 + 1))} := fun ω ↦
          Set.ext fun w ↦ mem_tzBallAvoid_iff
        simp_rw [heq]
        exact (hprob_ball j₀ (edistAvoid G x v) (edistAvoidToSet G x v)
          (fun _ _ hb ↦ edistAvoidToSet_le_of_mem hb)).trans htail_le
      calc
        _ ≤ ∑ _j₀ : Fin (k' - 1), ∑ _v : V, ∑ _x : V, (1 / (n : ℝ) ^ 5) :=
            Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun v _ ↦
              Finset.sum_le_sum fun x _ ↦ hterm j₀ v x
        _ = ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) := by
            simp [Finset.sum_const, nsmul_eq_mul, n]; ring
    have hk'1_le_n : ((k' - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hk'log' : k' ≤ Nat.ceil (Real.log (n : ℝ)) + 1 := hk'log
      have h1 : k' - 1 ≤ Nat.ceil (Real.log (n : ℝ)) := by omega
      have h2 : (Nat.ceil (Real.log (n : ℝ)) : ℝ) < Real.log (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one hlog_pos.le
      have h3 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
      have h4 : ((k' - 1 : ℕ) : ℝ) ≤ (Nat.ceil (Real.log (n : ℝ)) : ℝ) := by exact_mod_cast h1
      linarith
    have hnum_le : ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) +
        ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) ≤ 1 / 2 := by
      have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := pow_pos hn_pos 5
      have hlhs : ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) +
          ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 5) =
          ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / (n : ℝ) ^ 5 := by ring
      rw [hlhs, div_le_iff₀ hn5]
      have hnn : (0 : ℝ) ≤ ((k' - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ((k' - 1 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) + 1) ≤
          (n : ℝ) * (n : ℝ) * (2 * (n : ℝ)) := by nlinarith
      have hn3_le : 4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := by
        have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg hn_pos.le 3
        calc
          4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hsq h3
          _ = (n : ℝ) ^ 5 := by ring
      nlinarith
    linarith
  have hex_good : ∃ ω : Fin (k' - 1) → V → Bool, ¬ Bad ω := by
    by_contra hall
    push Not at hall
    have h1 : ∑ ω, (hierPMF ω).toReal * (if Bad ω then (1 : ℝ) else 0) = 1 := by
      have hrew : ∀ ω, (hierPMF ω).toReal * (if Bad ω then (1 : ℝ) else 0) = (hierPMF ω).toReal :=
        fun ω ↦ by simp [hall ω]
      simp_rw [hrew]
      exact hsum_hier_one
    linarith
  obtain ⟨ω, hgood⟩ := hex_good
  simp only [Bad, not_or, not_exists, not_lt] at hgood
  obtain ⟨htop_le, hstat_le, hav_le⟩ := hgood
  exact ⟨A_of ω, (hA_basic ω).1, (hA_basic ω).2.1, (hA_basic ω).2.2, htop_le,
    fun i hi v ↦ hstat_le ⟨i, hi⟩ v, fun i hi v x ↦ hav_le ⟨i, hi⟩ v x⟩

end ProbabilisticHierarchy

end Papers.arxiv_1001_0824

end
