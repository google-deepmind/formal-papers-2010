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

public import Papers.toc_v006a006.LowerBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Randomized Parallel Noisy Comparison Trees (Section 5.2, Theorem 1.3)

This module formalizes the lower-bound direction of Theorem 1.3 (and Corollary 1.4) in Section 5.2
of Goyal and Saks (*Rounds vs. Queries Tradeoff in Noisy Computation*, Theory of Computing 6(6),
2010, doi:10.4086/toc.2010.v006a006):

* Reduction from `OR_n` under random noise `ε = α^2` to `MAX_n` under comparison random noise `α`
  for `0 < α ≤ 1 / 32`, using the exact perturbation probabilities `q_{00}, q_{01}, q_{10}, q_{11}`.
* 15-copy lockstep parallel amplification (`randProdPow`) + 1-round majority read of the maximum
  coordinate, producing a randomized PNDT computing `OR_n` with error strictly less than `1 / 4`.
* Deduction of `log_{1/α}^*(n) ≤ r + C(α, K)` via Theorem 1.1 (`theorem_1_1_linear_queries`) and
  `logStar_sq_ge`.

## Main results

* `Papers.toc_v006a006.theorem_1_3_rand_max_lower_bound`: any randomized PNCT computing `MAX_n`
  with error at most `1 / 4` using at most `K * n` comparisons under random noise `α ∈ (0, 1/32]`
  requires at least `log_{1/α}^*(n) - C(α, K)` rounds.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### Encoding Boolean Inputs into Distinct Comparables and Perturbation Equations -/

/-- Strict injection from `Fin n` to `ℕ` encoding `x : Fin n → Bool` so that the maximum index
satisfies `x (maxIdx hn (yOfBool x)) = orFn n x`. -/
private def yOfBool {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℕ :=
  (if x i then n else 0) + i.val

private theorem yOfBool_injective {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (yOfBool x) := by
  intro i j hij
  unfold yOfBool at hij
  have hi := i.isLt
  have hj := j.isLt
  cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj] at hij
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

private theorem apply_maxIdx_yOfBool {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    x (maxIdx hn (yOfBool x)) = orFn n x := by
  by_cases hor : orFn n x = true
  · rw [hor]
    obtain ⟨i, hxi⟩ := orFn_eq_true_iff.mp hor
    have hle := le_apply_maxIdx hn (yOfBool x) i
    set m : Fin n := maxIdx hn (yOfBool x)
    unfold yOfBool at hle
    simp only [hxi, ite_true] at hle
    cases hm : x m
    · simp only [hm, Bool.false_eq_true, ite_false, zero_add] at hle
      have := m.isLt
      omega
    · rfl
  · have horf : orFn n x = false := Bool.eq_false_iff.mpr hor
    rw [horf]
    exact orFn_eq_false_iff.mp horf _

private theorem compOracle_yOfBool_lt {n : ℕ} (x : Fin n → Bool) (q : CompQuery n)
    (hlt : q.1.1 < q.1.2) :
    compOracle (yOfBool x) q = !(x q.1.1 && !x q.1.2) := by
  have h12 : q.1.1.val < q.1.2.val := hlt
  have h1 := q.1.1.isLt
  have h2 := q.1.2.isLt
  rcases Bool.eq_false_or_eq_true (x q.1.1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (x q.1.2) with hx2 | hx2 <;>
    (simp only [hx1, hx2, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      compOracle_eq_true_iff, compOracle_eq_false_iff, yOfBool, ite_true, ite_false,
      Bool.false_eq_true, zero_add]; omega)

private theorem compOracle_yOfBool_gt {n : ℕ} (x : Fin n → Bool) (q : CompQuery n)
    (hgt : q.1.2 < q.1.1) :
    compOracle (yOfBool x) q = (x q.1.2 && !x q.1.1) := by
  have h21 : q.1.2.val < q.1.1.val := hgt
  have h1 := q.1.1.isLt
  have h2 := q.1.2.isLt
  rcases Bool.eq_false_or_eq_true (x q.1.1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (x q.1.2) with hx2 | hx2 <;>
    (simp only [hx1, hx2, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      compOracle_eq_true_iff, compOracle_eq_false_iff, yOfBool, ite_true, ite_false,
      Bool.false_eq_true, zero_add]; omega)

/-- Exact perturbation probabilities `q_{00}, q_{01}, q_{10}, q_{11}` of Section 5.2 with
`ε = α ^ 2`. -/
private noncomputable def qPert (α : ℝ) : Bool × Bool → ℝ
  | (false, false) => (α - α ^ 2 + α ^ 4 - 2 * α ^ 3 + 2 * α ^ 5) / (1 - 2 * α ^ 2) ^ 2
  | (false, true)  => (α + α ^ 4 - 4 * α ^ 3 + 2 * α ^ 5) / (1 - 2 * α ^ 2) ^ 2
  | (true, false)  => (1 - α - 2 * α ^ 2 + α ^ 4 + 2 * α ^ 5) / (1 - 2 * α ^ 2) ^ 2
  | (true, true)   => (α - α ^ 2 + α ^ 4 - 2 * α ^ 3 + 2 * α ^ 5) / (1 - 2 * α ^ 2) ^ 2

private theorem qPert_bounds {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 32) (p : Bool × Bool) :
    0 ≤ qPert α p ∧ qPert α p ≤ 1 := by
  have hD : 0 < (1 - 2 * α ^ 2) ^ 2 := by
    have : 0 < 1 - 2 * α ^ 2 := by nlinarith
    positivity
  have hα2 : α ^ 2 ≤ α / 32 := by nlinarith
  have hα3 : α ^ 3 ≤ α / 1024 := by nlinarith
  have hα4 : α ^ 4 ≤ α / 32768 := by nlinarith
  have hα5 : α ^ 5 ≤ α / 1048576 := by nlinarith
  have hα4_nn : 0 ≤ α ^ 4 := by positivity
  have hα5_nn : 0 ≤ α ^ 5 := by positivity
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    (simp only [qPert]; constructor; exact div_nonneg (by nlinarith) hD.le;
      exact (div_le_one hD).mpr (by nlinarith))

/-- Single-query perturbation table distribution for a comparison query `q`. -/
private noncomputable def pertPMF {n : ℕ} (α : ℝ) (q : CompQuery n) :
    PMF (Bool × Bool → Bool) :=
  pi fun p : Bool × Bool =>
    bernoulliPMF (if q.1.2 < q.1.1 then 1 - qPert α p else qPert α p)

/-- Exact single-query simulation identity: querying `(min q, max q)` under random noise `α^2` and
applying the independent perturbation table `pertPMF α q` reproduces `compOracle (yOfBool x) q`
corrupted by independent random noise `α`. -/
private theorem one_query_sim_law {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 32)
    (x : Fin n → Bool) (q : CompQuery n) :
    let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
    let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
    ((pertPMF α q).bind fun tbl =>
      (randomDist (Fin 2) (α ^ 2)).map fun η =>
        !(tbl (xor (x a) (η 0), xor (x b) (η 1)))) =
      (bernoulliPMF α).map (xor (compOracle (yOfBool x) q)) := by
  classical
  intro a b
  have hε0 : 0 ≤ α ^ 2 := by positivity
  have hε1 : α ^ 2 ≤ 1 := by nlinarith
  have hα1 : α ≤ 1 := by linarith
  have hD_ne : (1 - 2 * α ^ 2) ^ 2 ≠ 0 := by
    have : 0 < 1 - 2 * α ^ 2 := by nlinarith
    positivity
  -- Express LHS at `false` by summing over `(η 0, η 1)` and using `pi_map_eval`
  have hlhs_false :
      (((pertPMF α q).bind fun tbl =>
        (randomDist (Fin 2) (α ^ 2)).map fun η =>
          !(tbl (xor (x a) (η 0), xor (x b) (η 1)))) false).toReal =
      ∑ η : Fin 2 → Bool, (randomDist (Fin 2) (α ^ 2) η).toReal *
        (if q.1.2 < q.1.1 then 1 - qPert α (xor (x a) (η 0), xor (x b) (η 1))
         else qPert α (xor (x a) (η 0), xor (x b) (η 1))) := by
    have hcomm :
        ((pertPMF α q).bind fun tbl =>
          (randomDist (Fin 2) (α ^ 2)).map fun η =>
            !(tbl (xor (x a) (η 0), xor (x b) (η 1)))) =
        (randomDist (Fin 2) (α ^ 2)).bind fun η =>
          (pertPMF α q).map fun tbl => !(tbl (xor (x a) (η 0), xor (x b) (η 1))) := by
      simp only [PMF.map]
      rw [PMF.bind_comm]
      rfl
    rw [hcomm, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun η _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    set p : Bool × Bool := (xor (x a) (η 0), xor (x b) (η 1))
    have hmap : ((pertPMF α q).map fun tbl => !(tbl p)) =
        (bernoulliPMF (if q.1.2 < q.1.1 then 1 - qPert α p else qPert α p)).map (!·) := by
      have h1 : ((pertPMF α q).map fun tbl => !(tbl p)) =
          ((pertPMF α q).map fun tbl => tbl p).map (!·) := by
        rw [PMF.map_comp]; rfl
      rw [h1, pertPMF, pi_map_eval]
    rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hp := qPert_bounds hα0 hα p
    have hq_01 : 0 ≤ (if q.1.2 < q.1.1 then 1 - qPert α p else qPert α p) ∧
        (if q.1.2 < q.1.1 then 1 - qPert α p else qPert α p) ≤ 1 := by
      split_ifs <;> constructor <;> linarith
    simp [bernoulliPMF_apply_true hq_01.1 hq_01.2]
  -- Evaluate the 4-term sum over `Fin 2 → Bool` explicitly
  have hsum4 : ∀ f : Bool × Bool → ℝ,
      (∑ η : Fin 2 → Bool, (randomDist (Fin 2) (α ^ 2) η).toReal *
        f (xor (x a) (η 0), xor (x b) (η 1))) =
      (1 - α ^ 2) ^ 2 * f (x a, x b) +
      (1 - α ^ 2) * α ^ 2 * f (x a, !x b) +
      α ^ 2 * (1 - α ^ 2) * f (!x a, x b) +
      (α ^ 2) ^ 2 * f (!x a, !x b) := by
    intro f
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun η => (η 0, η 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun η => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e2, Equiv.coe_fn_symm_mk, randomDist_apply, Fin.prod_univ_two,
      ENNReal.toReal_mul, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      bernoulliPMF_apply_true hε0 hε1, bernoulliPMF_apply_false hε0 hε1,
      Bool.xor_false, Bool.xor_true]
    ring
  -- Check equality at `false` (and `true` follows since both PMFs sum to 1)
  have heq_false :
      (((pertPMF α q).bind fun tbl =>
        (randomDist (Fin 2) (α ^ 2)).map fun η =>
          !(tbl (xor (x a) (η 0), xor (x b) (η 1)))) false).toReal =
      (((bernoulliPMF α).map (xor (compOracle (yOfBool x) q))) false).toReal := by
    rw [hlhs_false, hsum4 (fun p => if q.1.2 < q.1.1 then 1 - qPert α p else qPert α p)]
    have hrhs : (((bernoulliPMF α).map (xor (compOracle (yOfBool x) q))) false).toReal =
        if compOracle (yOfBool x) q then α else 1 - α := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases compOracle (yOfBool x) q <;>
        simp [bernoulliPMF_apply_true hα0.le hα1, bernoulliPMF_apply_false hα0.le hα1]
    rw [hrhs]
    rcases lt_or_gt_of_ne q.2 with hlt | hgt
    · have hnot : ¬ (q.1.2 < q.1.1) := not_lt.mpr hlt.le
      have ha : a = q.1.1 := by simp [a, hlt]
      have hb : b = q.1.2 := by simp [b, hlt]
      rw [compOracle_yOfBool_lt x q hlt, ha, hb]
      simp only [hnot, ite_false]
      cases hx1 : x q.1.1 <;> cases hx2 : x q.1.2 <;>
        (simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
            Bool.false_eq_true, ite_true, ite_false, qPert];
          apply mul_right_cancel₀ hD_ne;
          simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hD_ne];
          ring)
    · have hnot : ¬ (q.1.1 < q.1.2) := not_lt.mpr hgt.le
      have ha : a = q.1.2 := by simp [a, hnot]
      have hb : b = q.1.1 := by simp [b, hnot]
      rw [compOracle_yOfBool_gt x q hgt, ha, hb]
      simp only [hgt, ite_true]
      cases hx1 : x q.1.1 <;> cases hx2 : x q.1.2 <;>
        (simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
            Bool.false_eq_true, ite_true, ite_false, qPert];
          apply mul_right_cancel₀ hD_ne;
          simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hD_ne];
          ring)
  ext c
  have h1 : ∀ P Q : PMF Bool, (P false).toReal = (Q false).toReal → P c = Q c := by
    intro P Q hf
    have hPf : P false = Q false :=
      (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top P false) (PMF.apply_ne_top Q false)).mp hf
    cases c
    · exact hPf
    · have hPsum := P.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at hPsum
      have hQsum := Q.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at hQsum
      have hP1 : (P true).toReal + (P false).toReal = 1 := by
        rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hPsum,
          ENNReal.toReal_one]
      have hQ1 : (Q true).toReal + (Q false).toReal = 1 := by
        rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hQsum,
          ENNReal.toReal_one]
      have ht : (P true).toReal = (Q true).toReal := by linarith
      exact (ENNReal.toReal_eq_toReal_iff'
        (PMF.apply_ne_top P true) (PMF.apply_ne_top Q true)).mp ht
  exact h1 _ _ heq_false

/-! ### Full Tree Simulation `CompQuery n → Fin n` -/

/-- Deterministic simulation of a comparison tree `t` given a site-indexed perturbation table. -/
private def simCompDetTree {n : ℕ} {β : Type*} :
    (t : ParallelDecisionTree (CompQuery n) β) → (t.Site → Bool × Bool → Bool) →
      ParallelDecisionTree (Fin n) β
  | .leaf out, _ => .leaf out
  | .node m qs ch, pert =>
    let qs2 : Fin (m * 2) → Fin n := fun idx =>
      let p := finProdFinEquiv.symm idx
      let q := qs p.1
      if p.2 = 0 then (if q.1.1 < q.1.2 then q.1.1 else q.1.2)
      else (if q.1.1 < q.1.2 then q.1.2 else q.1.1)
    .node (m * 2) qs2 fun ans2 =>
      let simAns : Fin m → Bool := fun u =>
        !(pert (.inl u) (ans2 (finProdFinEquiv (u, 0)), ans2 (finProdFinEquiv (u, 1))))
      simCompDetTree (ch simAns) (fun s => pert (.inr ⟨simAns, s⟩))

private theorem simCompDetTree_rounds_queries {n : ℕ} {β : Type*} :
    ∀ (t : ParallelDecisionTree (CompQuery n) β) (pert : t.Site → Bool × Bool → Bool),
      (simCompDetTree t pert).rounds ≤ t.rounds ∧
      (simCompDetTree t pert).queries ≤ 2 * t.queries
  | .leaf _, _ => ⟨by simp [simCompDetTree], by simp [simCompDetTree]⟩
  | .node m qs ch, pert => by
    simp only [simCompDetTree]
    refine ⟨?_, ?_⟩
    · rw [ParallelDecisionTree.rounds_node, ParallelDecisionTree.rounds_node]
      refine Nat.add_le_add_left (Finset.sup_le fun ans2 _ => ?_) 1
      exact le_trans (simCompDetTree_rounds_queries _ _).1
        (Finset.le_sup (f := fun ans => (ch ans).rounds) (Finset.mem_univ _))
    · rw [ParallelDecisionTree.queries_node, ParallelDecisionTree.queries_node]
      have hsup : Finset.univ.sup (fun ans2 : Fin (m * 2) → Bool =>
          (simCompDetTree (ch fun u => !(pert (.inl u)
            (ans2 (finProdFinEquiv (u, 0)), ans2 (finProdFinEquiv (u, 1)))))
            (fun s => pert (.inr ⟨_, s⟩))).queries) ≤
          2 * Finset.univ.sup (fun ans => (ch ans).queries) :=
        Finset.sup_le fun ans2 _ =>
          le_trans (simCompDetTree_rounds_queries _ _).2
            (Nat.mul_le_mul_left 2
              (Finset.le_sup (f := fun ans => (ch ans).queries) (Finset.mem_univ _)))
      omega

/-- Site-level perturbation table distribution in split form for a comparison tree `t`. -/
private noncomputable def sitePertDist {n : ℕ} {β : Type*} (α : ℝ) :
    (t : ParallelDecisionTree (CompQuery n) β) → PMF (t.Site → Bool × Bool → Bool)
  | .leaf _ => PMF.pure Empty.elim
  | .node m qs ch =>
    (pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
      (pi fun ans : Fin m → Bool => sitePertDist α (ch ans)).map fun p₁ s =>
        match s with
        | .inl u => p₀ u
        | .inr ⟨ans, s'⟩ => p₁ ans s'

/-- Randomized PNDT simulating a deterministic comparison tree `t` under noise `α` using Boolean
noise `α ^ 2`. -/
private noncomputable def simCompRandTree {n : ℕ} {β : Type*} (α : ℝ)
    (t : ParallelDecisionTree (CompQuery n) β) : RandomizedPDT (Fin n) β :=
  (sitePertDist α t).map (simCompDetTree t)

private theorem simCompRandTree_evalRandom {n : ℕ} {β : Type*} {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ 1 / 32) (t : ParallelDecisionTree (CompQuery n) β) (x : Fin n → Bool) :
    (simCompRandTree α t).evalRandom (α ^ 2) x = t.evalRandom α (compOracle (yOfBool x)) := by
  induction t with
  | leaf out =>
    rw [simCompRandTree, RandomizedPDT.evalRandom_map]
    simp [sitePertDist, simCompDetTree, ParallelDecisionTree.evalRandom_leaf]
  | node m qs ch ih =>
    classical
    rw [simCompRandTree, RandomizedPDT.evalRandom_map, sitePertDist, PMF.bind_bind]
    have hstep : ∀ p₀ : Fin m → Bool × Bool → Bool,
        (((pi fun ans : Fin m → Bool => sitePertDist α (ch ans)).map fun p₁ s =>
            match s with | .inl u => p₀ u | .inr ⟨ans, s'⟩ => p₁ ans s').bind fun pert =>
          (simCompDetTree (.node m qs ch) pert).evalRandom (α ^ 2) x) =
        (randomDist (Fin (m * 2)) (α ^ 2)).bind fun η =>
          let simAns : Fin m → Bool := fun u =>
            let q := qs u
            let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
            let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
            !(p₀ u (xor (x a) (η (finProdFinEquiv (u, 0))),
              xor (x b) (η (finProdFinEquiv (u, 1)))))
          (ch simAns).evalRandom α (compOracle (yOfBool x)) := by
      intro p₀
      rw [PMF.bind_map]
      dsimp only [Function.comp_def, simCompDetTree]
      simp_rw [ParallelDecisionTree.evalRandom_node]
      rw [PMF.bind_comm]
      congr 1
      funext η
      have harg : (fun u : Fin m =>
          !(p₀ u
            (xor (x (if (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).2 = 0 then
                if (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.1 <
                    (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.2
                then (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.1
                else (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.2
              else
                if (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.1 <
                    (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.2
                then (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.2
                else (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (0 : Fin 2)))).1).1.1))
              (η (finProdFinEquiv (u, (0 : Fin 2)))),
            xor (x (if (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).2 = 0 then
                if (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.1 <
                    (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.2
                then (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.1
                else (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.2
              else
                if (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.1 <
                    (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.2
                then (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.2
                else (qs (finProdFinEquiv.symm (finProdFinEquiv (u, (1 : Fin 2)))).1).1.1))
              (η (finProdFinEquiv (u, (1 : Fin 2))))))) =
          (fun u : Fin m =>
            let q := qs u
            let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
            let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
            !(p₀ u (xor (x a) (η (finProdFinEquiv (u, (0 : Fin 2)))),
              xor (x b) (η (finProdFinEquiv (u, (1 : Fin 2))))))) := by
        funext u
        simp [finProdFinEquiv.symm_apply_apply]
      rw [harg]
      set simAns : Fin m → Bool := fun u =>
        let q := qs u
        let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
        let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
        !(p₀ u (xor (x a) (η (finProdFinEquiv (u, 0))),
          xor (x b) (η (finProdFinEquiv (u, 1)))))
      have hpi :
          ((pi fun ans : Fin m → Bool => sitePertDist α (ch ans)).bind fun p₁ =>
            (simCompDetTree (ch simAns) (p₁ simAns)).evalRandom (α ^ 2) x) =
          (((pi fun ans : Fin m → Bool => sitePertDist α (ch ans)).map fun p₁ => p₁ simAns).bind
            fun pert => (simCompDetTree (ch simAns) pert).evalRandom (α ^ 2) x) := by
        rw [PMF.bind_map]; rfl
      rw [hpi, pi_map_eval]
      have hih := ih simAns
      rwa [simCompRandTree, RandomizedPDT.evalRandom_map] at hih
    simp_rw [hstep]
    -- Show the simulated round-1 answer vector has the exact product law `pi (fun u => ...)`
    have hround1 :
        ((pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
          (randomDist (Fin (m * 2)) (α ^ 2)).map fun η u =>
            let q := qs u
            let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
            let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
            !(p₀ u (xor (x a) (η (finProdFinEquiv (u, 0))),
              xor (x b) (η (finProdFinEquiv (u, 1)))))) =
        (randomDist (Fin m) α).map (fun η' u => xor (compOracle (yOfBool x) (qs u)) (η' u)) := by
      -- Identify `randomDist (Fin (m * 2))` with `pi fun _ => randomDist (Fin 2)`
      have hsplit2 :
          (randomDist (Fin (m * 2)) (α ^ 2)).map (fun η (u : Fin m) (j : Fin 2) =>
            η (finProdFinEquiv (u, j))) =
          pi (fun _ : Fin m => randomDist (Fin 2) (α ^ 2)) := by
        ext g
        rw [PMF.map_apply, tsum_fintype, pi_apply]
        simp_rw [randomDist_apply]
        let g' : Fin (m * 2) → Bool :=
          fun idx => g (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        rw [Finset.sum_eq_single g']
        · have heq : g = fun u j => g' (finProdFinEquiv (u, j)) := by
            funext u j
            dsimp only [g']
            rw [finProdFinEquiv.symm_apply_apply]
          rw [ite_eq_left heq, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => ?_
          dsimp only [g']
          rw [finProdFinEquiv.symm_apply_apply]
        · intro η _ hne
          have hne' : g ≠ fun u j => η (finProdFinEquiv (u, j)) := by
            intro h
            apply hne
            funext idx
            have h1 := congrFun (congrFun h (finProdFinEquiv.symm idx).1)
              (finProdFinEquiv.symm idx).2
            dsimp only [g']
            rw [h1, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
          exact ite_eq_right hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrew :
          ((pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
            (randomDist (Fin (m * 2)) (α ^ 2)).map fun η u =>
              let q := qs u
              let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
              let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
              !(p₀ u (xor (x a) (η (finProdFinEquiv (u, 0))),
                xor (x b) (η (finProdFinEquiv (u, 1)))))) =
          ((pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
            (pi fun _ : Fin m => randomDist (Fin 2) (α ^ 2)).map fun η2 u =>
              let q := qs u
              let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
              let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
              !(p₀ u (xor (x a) (η2 u 0), xor (x b) (η2 u 1)))) := by
        congr 1; funext p₀
        rw [← hsplit2, PMF.map_comp]; rfl
      rw [hrew]
      have hpi_lhs :
          ((pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
            (pi fun _ : Fin m => randomDist (Fin 2) (α ^ 2)).map fun η2 u =>
              let q := qs u
              let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
              let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
              !(p₀ u (xor (x a) (η2 u 0), xor (x b) (η2 u 1)))) =
          pi fun u : Fin m =>
            (pertPMF α (qs u)).bind fun tbl =>
              (randomDist (Fin 2) (α ^ 2)).map fun η =>
                let q := qs u
                let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
                let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
                !(tbl (xor (x a) (η 0), xor (x b) (η 1))) := by
        rw [pi_bind]
        congr 1; funext p₀
        rw [pi_map]
      rw [hpi_lhs]
      have hpi_rhs :
          (randomDist (Fin m) α).map (fun η' u => xor (compOracle (yOfBool x) (qs u)) (η' u)) =
          pi fun u : Fin m => (bernoulliPMF α).map (xor (compOracle (yOfBool x) (qs u))) := by
        have hrand : randomDist (Fin m) α = pi (fun _ : Fin m => bernoulliPMF α) := by
          ext v; rw [randomDist_apply, pi_apply]
        rw [hrand]
        exact (pi_map (fun _ : Fin m => bernoulliPMF α)
          (fun u => xor (compOracle (yOfBool x) (qs u)))).symm
      rw [hpi_rhs]
      congr 1
      funext u
      exact one_query_sim_law hα0 hα x (qs u)
    rw [ParallelDecisionTree.evalRandom_node]
    have hcomp_lhs :
        ((pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
          (randomDist (Fin (m * 2)) (α ^ 2)).bind fun η =>
            (ch fun u =>
              let q := qs u
              let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
              let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
              !(p₀ u (xor (x a) (η (finProdFinEquiv (u, 0))),
                xor (x b) (η (finProdFinEquiv (u, 1)))))).evalRandom α (compOracle (yOfBool x))) =
        (((pi fun u : Fin m => pertPMF α (qs u)).bind fun p₀ =>
          (randomDist (Fin (m * 2)) (α ^ 2)).map fun η u =>
            let q := qs u
            let a := if q.1.1 < q.1.2 then q.1.1 else q.1.2
            let b := if q.1.1 < q.1.2 then q.1.2 else q.1.1
            !(p₀ u (xor (x a) (η (finProdFinEquiv (u, 0))),
              xor (x b) (η (finProdFinEquiv (u, 1)))))).bind fun ans =>
          (ch ans).evalRandom α (compOracle (yOfBool x))) := by
      rw [PMF.bind_bind]
      congr 1; funext p₀
      rw [PMF.bind_map]; rfl
    have hcomp_rhs :
        ((randomDist (Fin m) α).bind fun η' =>
          (ch fun u => xor (compOracle (yOfBool x) (qs u)) (η' u)).evalRandom α
            (compOracle (yOfBool x))) =
        (((randomDist (Fin m) α).map fun η' u =>
            xor (compOracle (yOfBool x) (qs u)) (η' u)).bind fun ans =>
          (ch ans).evalRandom α (compOracle (yOfBool x))) := by
      rw [PMF.bind_map]; rfl
    rw [hcomp_lhs, hround1, ← hcomp_rhs]

/-! ### Parallel Lockstep Amplification `randProdPow` and Final Majority Read -/

/-- `k` independent lockstep parallel copies of a randomized PNDT `T`. -/
private noncomputable def randProdPow {ι α : Type*} :
    (k : ℕ) → RandomizedPDT ι α → RandomizedPDT ι (Fin k → α)
  | 0, _ => PMF.pure (.leaf Fin.elim0)
  | k + 1, T =>
    T.bind fun t₀ =>
      (randProdPow k T).map fun tRest =>
        (ParallelDecisionTree.prodTree t₀ tRest).mapOutput (fun p => Fin.cons p.1 p.2)

private theorem randProdPow_rounds_queries {ι α : Type*} {r Q : ℕ} {T : RandomizedPDT ι α}
    (hR : T.RoundsLe r) (hQ : T.QueriesLe Q) :
    ∀ k : ℕ, (randProdPow k T).RoundsLe r ∧ (randProdPow k T).QueriesLe (k * Q)
  | 0 => ⟨fun t ht => by
      simp only [randProdPow, PMF.mem_support_pure_iff] at ht; subst ht; simp,
    fun t ht => by
      simp only [randProdPow, PMF.mem_support_pure_iff] at ht; subst ht; simp⟩
  | k + 1 => by
    obtain ⟨ihR, ihQ⟩ := randProdPow_rounds_queries hR hQ k
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [randProdPow, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
      rcases ht with ⟨t₀, ht₀, tRest, htRest, rfl⟩
      rw [ParallelDecisionTree.rounds_mapOutput]
      exact le_trans (ParallelDecisionTree.rounds_prodTree_le t₀ tRest)
        (max_le (hR t₀ ht₀) (ihR tRest htRest))
    · intro t ht
      simp only [randProdPow, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
      rcases ht with ⟨t₀, ht₀, tRest, htRest, rfl⟩
      rw [ParallelDecisionTree.queries_mapOutput]
      have h1 := ParallelDecisionTree.queries_prodTree_le t₀ tRest
      have h2 := hQ t₀ ht₀
      have h3 := ihQ tRest htRest
      have hmul : (k + 1) * Q = Q + k * Q := by ring
      omega

private theorem randProdPow_succ {ι α : Type*} (k : ℕ) (T : RandomizedPDT ι α) :
    randProdPow (k + 1) T =
      T.bind fun t₀ =>
        (randProdPow k T).map fun tRest =>
          (ParallelDecisionTree.prodTree t₀ tRest).mapOutput (fun p => Fin.cons p.1 p.2) := rfl

private theorem randProdPow_evalRandom {ι α : Type*} [Finite α] (ε : ℝ) (T : RandomizedPDT ι α)
    (x : ι → Bool) :
    ∀ k : ℕ, (randProdPow k T).evalRandom ε x = pi (fun _ : Fin k => T.evalRandom ε x)
  | 0 => by
    ext f
    have hf : f = Fin.elim0 := funext fun i => i.elim0
    subst hf
    rw [randProdPow, RandomizedPDT.evalRandom_pure, ParallelDecisionTree.evalRandom_leaf, pi_apply]
    simp
  | k + 1 => by
    have ih := randProdPow_evalRandom ε T x k
    rw [pi_fin_succ, ← ih, randProdPow_succ, RandomizedPDT.evalRandom_bind,
      RandomizedPDT.evalRandom_bind_left]
    congr 1; funext t₀
    rw [RandomizedPDT.evalRandom_map]
    simp_rw [ParallelDecisionTree.evalRandom_mapOutput, ParallelDecisionTree.evalRandom_prodTree,
      PMF.map_bind, PMF.map_comp, RandomizedPDT.map_evalRandom]
    rw [PMF.bind_comm]
    rfl

/-- Strict majority vote over `Fin k → α` (with fallback `fb`). -/
private noncomputable def majorityElem {α : Type*} [DecidableEq α] {k : ℕ} (fb : α)
    (v : Fin k → α) : α := by
  classical
  exact if h : ∃ a : α, k < 2 * (Finset.univ.filter fun i : Fin k => v i = a).card then
    Classical.choose h
  else fb

private theorem majorityElem_eq_of_strict_maj {α : Type*} [DecidableEq α] {k : ℕ} (fb : α)
    (v : Fin k → α) {a₀ : α}
    (h : k < 2 * (Finset.univ.filter fun i : Fin k => v i = a₀).card) :
    majorityElem fb v = a₀ := by
  classical
  have hex : ∃ a : α, k < 2 * (Finset.univ.filter fun i : Fin k => v i = a).card := ⟨a₀, h⟩
  unfold majorityElem
  simp only [hex, dite_true]
  set a := Classical.choose hex with ha_def
  have ha := Classical.choose_spec hex
  rw [← ha_def] at ha
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => v i = a)
      (Finset.univ.filter fun i : Fin k => v i = a₀) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (h1.symm.trans h2)
  have hle : (Finset.univ.filter fun i : Fin k => v i = a).card +
      (Finset.univ.filter fun i : Fin k => v i = a₀).card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  omega

/-- Single-round majority read of coordinate `j : Fin n` repeated `k` times. -/
private def readMajTree {n : ℕ} (j : Fin n) (k : ℕ) : ParallelDecisionTree (Fin n) Bool :=
  .node k (fun _ => j) fun ans =>
    .leaf (decide (k < 2 * (Finset.univ.filter fun i : Fin k => ans i = true).card))

private theorem rounds_readMajTree {n : ℕ} (j : Fin n) (k : ℕ) :
    (readMajTree j k).rounds = 1 := by
  simp [readMajTree, ParallelDecisionTree.rounds_node]

private theorem queries_readMajTree {n : ℕ} (j : Fin n) (k : ℕ) :
    (readMajTree j k).queries = k := by
  simp [readMajTree, ParallelDecisionTree.queries_node]

private theorem readMajTree_error_le {n : ℕ} (j : Fin n) (k : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) (x : Fin n → Bool) :
    (((readMajTree j k).evalRandom ε x).toOuterMeasure {b | b ≠ x j}).toReal ≤
      (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
  classical
  have hmaj := random_majority_error_le (k := k) hε0 hε_half
  refine le_trans ?_ hmaj
  rw [readMajTree, ParallelDecisionTree.evalRandom_node]
  have hmap : ((randomDist (Fin k) ε).bind fun η =>
      (ParallelDecisionTree.leaf (decide (k < 2 * (Finset.univ.filter fun i : Fin k =>
        xor (x j) (η i) = true).card))).evalRandom ε x) =
      (randomDist (Fin k) ε).map fun η =>
        decide (k < 2 * (Finset.univ.filter fun i : Fin k => xor (x j) (η i) = true).card) := by
    simp only [ParallelDecisionTree.evalRandom_leaf, PMF.map, Function.comp_def]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)).mpr
    ((randomDist (Fin k) ε).toOuterMeasure.mono fun η hη => ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hη ⊢
  cases hxj : x j
  · have hfilt : (Finset.univ.filter fun i : Fin k => xor (x j) (η i) = true) =
        Finset.univ.filter fun i : Fin k => η i = true := by ext i; simp [hxj]
    rw [hfilt, hxj] at hη
    simp only [ne_eq, decide_eq_false_iff_not, not_not] at hη
    omega
  · have hfilt : (Finset.univ.filter fun i : Fin k => xor (x j) (η i) = true) =
        Finset.univ.filter fun i : Fin k => ¬ η i = true := by ext i; simp [hxj]
    rw [hfilt, hxj] at hη
    simp only [ne_eq, decide_eq_true_eq, not_lt] at hη
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => η i = true)
        (Finset.univ.filter fun i : Fin k => ¬ η i = true) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion : (Finset.univ.filter fun i : Fin k => η i = true) ∪
        (Finset.univ.filter fun i : Fin k => ¬ η i = true) = Finset.univ := by
      ext i; simp
    have htot : (Finset.univ.filter fun i : Fin k => η i = true).card +
        (Finset.univ.filter fun i : Fin k => ¬ η i = true).card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega

/-! ### Theorem 1.3 Lower Bound -/

/-- **Theorem 1.3 (Lower Bound)**: for every `α ∈ (0, 1 / 32]` and every query factor `K : ℝ`,
there exists `C = C(α, K)` such that any randomized PNCT computing `MAX_n` with error at most
`1 / 4` in `r ≥ 1` rounds using at most `K * n` comparisons in the random noise model (hence also
under static or clairvoyant adversaries) requires `log_{1/α}^*(n) ≤ r + C`. -/
theorem theorem_1_3_rand_max_lower_bound {α K : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 32) :
    ∃ C : ℕ, ∀ (n r Q : ℕ) (hn : 0 < n), 0 < r → (Q : ℝ) ≤ K * (n : ℝ) →
      ∀ (T : RandomizedPDT (CompQuery n) (Fin n)),
        T.RoundsLe r → T.QueriesLe Q → RandPNCTComputesMaxRandom hn α (1 / 4) T →
        logStar (1 / α) n ≤ r + C := by
  have hε0 : 0 < α ^ 2 := by positivity
  have hε_half : α ^ 2 < 1 / 2 := by nlinarith
  obtain ⟨C₁, hC₁⟩ := theorem_1_1_linear_queries (ε := α ^ 2) (K := 30 * K + 15) hε0 hε_half
  refine ⟨C₁ + 2, fun n r Q hn hr hQK T hR hQ hcomp => ?_⟩
  classical
  -- Step 1: Simulate `T` under Boolean noise `ε = α^2`, amplify by 15 copies, then read `x_j`
  let Tsim : RandomizedPDT (Fin n) (Fin n) := T.bind (simCompRandTree α)
  let fb : Fin n := ⟨0, hn⟩
  let Tamp : RandomizedPDT (Fin n) (Fin n) :=
    (randProdPow 15 Tsim).map (fun t => t.mapOutput (majorityElem fb))
  let Tor : RandomizedPDT (Fin n) Bool :=
    Tamp.map (fun t => ParallelDecisionTree.bindTree t (fun j => readMajTree j 15))
  have hTsim_R : Tsim.RoundsLe r := by
    intro t ht
    rcases (PMF.mem_support_bind_iff _ _ _).mp ht with ⟨tc, htc, ht'⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨pert, _, rfl⟩
    exact le_trans (simCompDetTree_rounds_queries tc pert).1 (hR tc htc)
  have hTsim_Q : Tsim.QueriesLe (2 * Q) := by
    intro t ht
    rcases (PMF.mem_support_bind_iff _ _ _).mp ht with ⟨tc, htc, ht'⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨pert, _, rfl⟩
    exact le_trans (simCompDetTree_rounds_queries tc pert).2
      (Nat.mul_le_mul_left 2 (hQ tc htc))
  have hTor_R : Tor.RoundsLe (r + 1) := by
    intro t ht
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨ta, hta, rfl⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hta with ⟨tp, htp, rfl⟩
    have htpR := (randProdPow_rounds_queries hTsim_R hTsim_Q 15).1 tp htp
    refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _ (r := 1)
      (fun j => (rounds_readMajTree j 15).le)) ?_
    rw [ParallelDecisionTree.rounds_mapOutput]; omega
  have hTor_Q : Tor.QueriesLe (30 * Q + 15) := by
    intro t ht
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨ta, hta, rfl⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hta with ⟨tp, htp, rfl⟩
    have htpQ := (randProdPow_rounds_queries hTsim_R hTsim_Q 15).2 tp htp
    refine le_trans (ParallelDecisionTree.queries_bindTree_le _ _ (q := 15)
      (fun j => (queries_readMajTree j 15).le)) ?_
    rw [ParallelDecisionTree.queries_mapOutput]; omega
  -- Step 2: Verify `Tor.ComputesRandomLt (α ^ 2) (1 / 4) (orFn n)`
  have hTor_comp : Tor.ComputesRandomLt (α ^ 2) (1 / 4) (orFn n) := by
    intro x
    let m_idx : Fin n := maxIdx hn (yOfBool x)
    have hm_or : x m_idx = orFn n x := apply_maxIdx_yOfBool hn x
    have hTsim_eval : Tsim.evalRandom (α ^ 2) x = T.evalRandom α (compOracle (yOfBool x)) :=
      RandomizedPDT.evalRandom_bind_eq T (simCompRandTree α) _ x
        (fun tc => simCompRandTree_evalRandom hα0 hα tc x)
    have hTsim_err :
        ((Tsim.evalRandom (α ^ 2) x).toOuterMeasure {j | j ≠ m_idx}).toReal ≤ 1 / 4 := by
      rw [hTsim_eval]
      exact hcomp (yOfBool x) (yOfBool_injective x)
    -- Bound error of `Tamp` via `clairvoyant_majority_error_le` on 15 i.i.d. indicators
    have hTamp_eval : Tamp.evalRandom (α ^ 2) x =
        (pi fun _ : Fin 15 => Tsim.evalRandom (α ^ 2) x).map (majorityElem fb) := by
      dsimp only [Tamp]
      rw [RandomizedPDT.evalRandom_mapOutput, randProdPow_evalRandom]
    have hTamp_err : ((Tamp.evalRandom (α ^ 2) x).toOuterMeasure {j | j ≠ m_idx}).toReal ≤
        (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 15 := by
      let errBit : Fin n → Bool := fun j => decide (j ≠ m_idx)
      let p : ℝ := ((Tsim.evalRandom (α ^ 2) x).toOuterMeasure {j | j ≠ m_idx}).toReal
      have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
      have hp14 : p ≤ 1 / 4 := hTsim_err
      have hmap_bern : (Tsim.evalRandom (α ^ 2) x).map errBit = bernoulliPMF p := by
        have htrue : (((Tsim.evalRandom (α ^ 2) x).map errBit) true).toReal = p := by
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
          dsimp only [p]
          rw [toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hne : j ≠ m_idx
          · have ht : true = errBit j := by simp [errBit, hne]
            have hm : j ∈ {j | j ≠ m_idx} := hne
            rw [ite_eq_left ht, ite_eq_left hm]
          · have ht : true ≠ errBit j := by simp [errBit, hne]
            have hm : j ∉ {j | j ≠ m_idx} := hne
            rw [ite_eq_right ht, ite_eq_right hm, ENNReal.toReal_zero]
        ext b
        have h1 : ∀ P Q : PMF Bool, (P true).toReal = (Q true).toReal → P b = Q b := by
          intro P Q ht
          have hPt : P true = Q true :=
            (ENNReal.toReal_eq_toReal_iff'
              (PMF.apply_ne_top P true) (PMF.apply_ne_top Q true)).mp ht
          cases b
          · have hPsum := P.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at hPsum
            have hQsum := Q.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at hQsum
            have hP1 : (P true).toReal + (P false).toReal = 1 := by
              rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hPsum,
                ENNReal.toReal_one]
            have hQ1 : (Q true).toReal + (Q false).toReal = 1 := by
              rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hQsum,
                ENNReal.toReal_one]
            exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top P false)
              (PMF.apply_ne_top Q false)).mp (by linarith)
          · exact hPt
        exact h1 _ _ (by rw [htrue, bernoulliPMF_apply_true hp0 (by linarith)])
      let μ_err : PMF (Fin 15 → Bool) :=
        (pi fun _ : Fin 15 => Tsim.evalRandom (α ^ 2) x).map (fun v i => errBit (v i))
      have hμ_eq : μ_err = randomDist (Fin 15) p := by
        have h1 : μ_err = pi fun _ : Fin 15 => (Tsim.evalRandom (α ^ 2) x).map errBit :=
          (pi_map (fun _ : Fin 15 => Tsim.evalRandom (α ^ 2) x) (fun _ => errBit)).symm
        rw [h1]
        simp_rw [hmap_bern]
        ext v; rw [randomDist_apply, pi_apply]
      have hmaj_p := random_majority_error_le (k := 15) hp0 (by linarith : p < 1 / 2)
      rw [← hμ_eq] at hmaj_p
      have hmaj : (μ_err.toOuterMeasure
          {η | 15 ≤ 2 * (Finset.univ.filter fun i => η i = true).card}).toReal ≤
          (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 15 := by
        refine le_trans hmaj_p (pow_le_pow_left₀ (by positivity) ?_ 15)
        have hsq : p * (1 - p) ≤ (1 / 4 : ℝ) * (1 - 1 / 4) := by nlinarith
        linarith [Real.sqrt_le_sqrt hsq]
      refine le_trans ?_ hmaj
      rw [hTamp_eval, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      refine (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
        (toOuterMeasure_ne_top _ _)).mpr ((pi _).toOuterMeasure.mono fun v hv => ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
      by_contra hlt
      push Not at hlt
      apply hv
      refine majorityElem_eq_of_strict_maj fb v ?_
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin 15 => errBit (v i) = true)
          (Finset.univ.filter fun i : Fin 15 => v i = m_idx) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [errBit, h2] at h1
      have hunion : (Finset.univ.filter fun i : Fin 15 => errBit (v i) = true) ∪
          (Finset.univ.filter fun i : Fin 15 => v i = m_idx) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          errBit, decide_eq_true_eq]; exact ne_or_eq (v i) m_idx
      have htot : (Finset.univ.filter fun i : Fin 15 => errBit (v i) = true).card +
          (Finset.univ.filter fun i : Fin 15 => v i = m_idx).card = 15 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    -- Combine `Tamp` error with `readMajTree m_idx 15` error
    have hTor_eval : Tor.evalRandom (α ^ 2) x =
        (Tamp.evalRandom (α ^ 2) x).bind (fun j => (readMajTree j 15).evalRandom (α ^ 2) x) :=
      RandomizedPDT.evalRandom_bindTree_map (α ^ 2) Tamp (fun j => readMajTree j 15) x
    have hTor_le : Tor.errorProbRandom (α ^ 2) x (orFn n x) ≤
        ((Tamp.evalRandom (α ^ 2) x).toOuterMeasure {j | j ≠ m_idx}).toReal +
        (((readMajTree m_idx 15).evalRandom (α ^ 2) x).toOuterMeasure
          {b | b ≠ x m_idx}).toReal := by
      rw [RandomizedPDT.errorProbRandom_eq_of_evalRandom hTor_eval, ← hm_or,
        toOuterMeasure_bind_eq_tsum, tsum_fintype,
        ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (toOuterMeasure_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul]
      rw [toOuterMeasure_apply_toReal]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m_idx),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ m_idx)]
      have hnot : m_idx ∉ ({j : Fin n | j ≠ m_idx} : Set (Fin n)) := by simp
      rw [ite_eq_right hnot, zero_add]
      have hm_le1 : (Tamp.evalRandom (α ^ 2) x m_idx).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ m_idx)
      have herr_nn : 0 ≤ (((readMajTree m_idx 15).evalRandom (α ^ 2) x).toOuterMeasure
          {b | b ≠ x m_idx}).toReal := ENNReal.toReal_nonneg
      have hm_term :
          (Tamp.evalRandom (α ^ 2) x m_idx).toReal *
            (((readMajTree m_idx 15).evalRandom (α ^ 2) x).toOuterMeasure
              {b | b ≠ x m_idx}).toReal ≤
          (((readMajTree m_idx 15).evalRandom (α ^ 2) x).toOuterMeasure
            {b | b ≠ x m_idx}).toReal := by nlinarith
      rw [add_comm]
      refine add_le_add ?_ hm_term
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : j ≠ m_idx := (Finset.mem_erase.mp hj).1
      have hmem : j ∈ ({j : Fin n | j ≠ m_idx} : Set (Fin n)) := hne
      rw [ite_eq_left hmem]
      have hle1 : (((readMajTree j 15).evalRandom (α ^ 2) x).toOuterMeasure
          {b | b ≠ x m_idx}).toReal ≤ 1 := by
        have := toOuterMeasure_le_one ((readMajTree j 15).evalRandom (α ^ 2) x) {b | b ≠ x m_idx}
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      nlinarith [ENNReal.toReal_nonneg (a := Tamp.evalRandom (α ^ 2) x j)]
    have hnum1 : (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 15 ≤ 1 / 7 := by
      have hsq : (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 2 = 3 / 4 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hlt1 : 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) ≤ 1 := by
        have hnn : 0 ≤ 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) := by positivity
        nlinarith
      have h14 : (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 14 = (3 / 4 : ℝ) ^ 7 := by
        rw [show (14 : ℕ) = 2 * 7 by norm_num, pow_mul, hsq]
      calc (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 15
          = (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 14 *
              (2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) := by rw [pow_succ]
        _ ≤ (3 / 4 : ℝ) ^ 7 * 1 := by
            rw [h14]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 7]
        _ ≤ 1 / 7 := by norm_num
    have hread := readMajTree_error_le m_idx 15 hε0.le hε_half x
    have hnum2 : (2 * Real.sqrt (α ^ 2 * (1 - α ^ 2))) ^ 15 ≤ 1 / 100 := by
      have h1 : 2 * Real.sqrt (α ^ 2 * (1 - α ^ 2)) ≤ 1 / 16 := by
        have hsq : α ^ 2 * (1 - α ^ 2) ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
        have := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by norm_num)] at this
        linarith
      calc (2 * Real.sqrt (α ^ 2 * (1 - α ^ 2))) ^ 15
          ≤ (1 / 16 : ℝ) ^ 15 := pow_le_pow_left₀ (by positivity) h1 15
        _ ≤ 1 / 100 := by norm_num
    linarith
  -- Step 3: Apply Theorem 1.1 (`theorem_1_1_linear_queries`) and `logStar_sq_ge`
  have hQ_bound : ((30 * Q + 15 : ℕ) : ℝ) ≤ (30 * K + 15) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith
  have hlb := hC₁ n (r + 1) (30 * Q + 15) hn (by omega) hQ_bound Tor hTor_R hTor_Q hTor_comp
  have hb4 : 4 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hsq_eq : (1 / α) ^ 2 = 1 / α ^ 2 := by ring
  have hsq := (logStar_sq_ge hb4 (n : ℝ)).1
  rw [hsq_eq] at hsq
  omega

end Papers.toc_v006a006
