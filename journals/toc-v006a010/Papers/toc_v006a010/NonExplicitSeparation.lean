module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky Alexander A. Sherstov, "A
   Separation of NP and coNP in Multiparty Communication Complexity", toc-v006a010, DOI:
   https://doi.org/10.4086/toc.2010.v006a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v006a010.Defs
public import Papers.toc_v006a010.Discrepancy
public import Papers.toc_v006a010.DualAndPattern
public import Papers.toc_v006a010.MultipartyPattern
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Multiparty Separation (Theorem 5.5) and Class-Separation Helpers

This module establishes the nondeterministic upper bound `N(F_α) ≤ ⌈log₂ n⌉ + 2` for the
multiparty OR pattern function, reusable player-reindexing and complexity-class separation lemmas,
and Theorem 5.5 of Gavinsky and Sherstov (2010) (`paper.md:451-486`).

## Main definitions

* `Papers.«toc-v006a010».reindexProtocol`: reindex the players of a deterministic NOF protocol
  along a bijection `e : ι₁ ≃ ι₂`.

## Main results

* `Papers.«toc-v006a010».nondetComplexity_reindex_le`,
  `Papers.«toc-v006a010».maComplexity_reindex_le`: invariance of `N` and `MA_ε` under player
  reindexing.
* `Papers.«toc-v006a010».coNP_not_subset_MA_of_poly_lb`: derive `coNP_k^{cc} ⊈ MA_k^{cc}` and
  `NP_k^{cc} ≠ coNP_k^{cc}` from a family with `O(log n)` co-nondeterministic cost and `n^Ω(1)`
  Merlin–Arthur lower bound.
* `Papers.«toc-v006a010».nondetComplexity_multipartyOR_le`: `N(F_α) ≤ Nat.clog 2 n + 2`.
* `Papers.«toc-v006a010».theorem_5_5`, `Papers.«toc-v006a010».theorem_5_5_classes`:
  Theorem 5.5 (`paper.md:451-486`).
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### Player-reindexing helpers and class-separation bridge -/

/-- Reindex the players of a deterministic NOF protocol along an equivalence `e : ι₁ ≃ ι₂`. -/
def reindexProtocol {ι₁ ι₂ : Type*} {A : Type*} (e : ι₁ ≃ ι₂) :
    NOF.Protocol (fun _ : ι₂ => A) Bool → NOF.Protocol (fun _ : ι₁ => A) Bool
  | .output z => .output z
  | .speak i send p₀ p₁ =>
      .speak (e.symm i)
        (fun v => send fun j => v ⟨e.symm j.1, fun h => j.2 (e.symm.injective h)⟩)
        (reindexProtocol e p₀) (reindexProtocol e p₁)

/-- Running a reindexed NOF protocol equals running the original protocol on reindexed inputs. -/
theorem run_reindexProtocol {ι₁ ι₂ : Type*} {A : Type*} (e : ι₁ ≃ ι₂)
    (p : NOF.Protocol (fun _ : ι₂ => A) Bool) (x : ι₁ → A) :
    (reindexProtocol e p).run x = p.run (fun i => x (e.symm i)) := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [reindexProtocol, NOF.Protocol.run_speak]
    rw [ih₀, ih₁]
    rfl

/-- Reindexing players preserves the depth of a deterministic NOF protocol. -/
theorem depth_reindexProtocol {ι₁ ι₂ : Type*} {A : Type*} (e : ι₁ ≃ ι₂)
    (p : NOF.Protocol (fun _ : ι₂ => A) Bool) :
    (reindexProtocol e p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [reindexProtocol, NOF.Protocol.depth_speak, ih₀, ih₁]

/-- Reindexing players preserves nondeterministic NOF communication complexity. -/
theorem nondetComplexity_reindex_le {ι₁ ι₂ : Type*} {A : Type*} (e : ι₁ ≃ ι₂)
    (F : (ι₂ → A) → Bool) :
    nondetComplexity (fun x : ι₁ → A => F (fun i => x (e.symm i))) ≤ nondetComplexity F := by
  refine le_nondetComplexity_iff.mpr fun P hP => ?_
  let Q : NondetProtocol (fun _ : ι₁ => A) :=
    { guessBits := P.guessBits
      commBits := P.commBits
      proto := fun w => reindexProtocol e (P.proto w)
      depth_le := fun w => by rw [depth_reindexProtocol]; exact P.depth_le w }
  refine (nondetComplexity_le_cost (P := Q) ⟨fun x hx => ?_, fun x hx w => ?_⟩).trans_eq rfl
  · obtain ⟨w, hw⟩ := hP.1 (fun i => x (e.symm i)) hx
    exact ⟨w, by rw [show Q.proto w = reindexProtocol e (P.proto w) from rfl, run_reindexProtocol,
      hw]⟩
  · rw [show Q.proto w = reindexProtocol e (P.proto w) from rfl, run_reindexProtocol]
    exact hP.2 (fun i => x (e.symm i)) hx w

/-- Reindexing players preserves Merlin–Arthur NOF communication complexity. -/
theorem maComplexity_reindex_le {ι₁ ι₂ : Type*} {A : Type*} (ε : ℝ) (e : ι₁ ≃ ι₂)
    (F : (ι₂ → A) → Bool) :
    maComplexity ε (fun x : ι₁ → A => F (fun i => x (e.symm i))) ≤ maComplexity ε F := by
  refine le_maComplexity_iff.mpr fun P hP => ?_
  let Q : MAProtocol (fun _ : ι₁ => A) :=
    { guessBits := P.guessBits
      commBits := P.commBits
      proto := fun w => (P.proto w).map (reindexProtocol e)
      depth_le := fun w => NOF.PublicCoin.depth_le_iff.mpr fun q hq => by
        obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        rw [depth_reindexProtocol]
        exact (NOF.PublicCoin.depth_le_depth hp).trans (P.depth_le w) }
  have herr (w : BitString P.guessBits) (b : Bool) (x : ι₁ → A) :
      (Q.proto w).errorProb (fun _ out => out = b) x =
        (P.proto w).errorProb (fun _ out => out = b) (fun i => x (e.symm i)) := by
    simp only [Q, NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb,
      PMF.toOuterMeasure_map_apply]
    congr 2
    ext p
    simp [run_reindexProtocol]
  refine (maComplexity_le_cost (P := Q) ⟨fun x hx => ?_, fun x hx w => ?_⟩).trans_eq rfl
  · obtain ⟨w, hw⟩ := hP.1 (fun i => x (e.symm i)) hx
    exact ⟨w, by rwa [herr]⟩
  · rw [herr]
    exact hP.2 (fun i => x (e.symm i)) hx w

/-- Any family `Ffam` with `coN(Ffam n) ≤ ⌈log₂ n⌉ + 2` and `MA(Ffam n) ≥ c * n ^ δ` for all
sufficiently large `n` belongs to `coNP_k^{cc} \ MA_k^{cc}`, hence separates `coNP_k^{cc}` from
`MA_k^{cc}`, `NP_k^{cc}`, and `BPP_k^{cc}`. -/
theorem coNP_not_subset_MA_of_poly_lb {k : ℕ → ℕ} {c δ : ℝ} {N : ℕ}
    (hc_pos : 0 < c) (hδ_pos : 0 < δ) (Ffam : CommFamily k)
    (hcoN : ∀ n ≥ N, coNondetComplexity (Ffam n) ≤ Nat.clog 2 n + 2)
    (hMA : ∀ n ≥ N, ∀ cost : ℕ, maComplexityStd (Ffam n) ≤ cost → c * (n : ℝ) ^ δ ≤ (cost : ℝ)) :
    Ffam ∈ coNPcc k ∧ Ffam ∉ MAcc k ∧
      ¬ (coNPcc k ⊆ MAcc k) ∧ NPcc k ≠ coNPcc k ∧ ¬ (coNPcc k ⊆ BPPcc k) := by
  have hF_coNP : Ffam ∈ coNPcc k := by
    refine ⟨max (N : ℝ) 4, by have := le_max_right (N : ℝ) 4; linarith, fun n hn => ?_⟩
    have hnN : N ≤ n := by
      have : (N : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      exact_mod_cast this.le
    have hn4 : 4 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hlog2 : 2 ≤ Real.logb 2 n := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 2) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
    refine ⟨Nat.clog 2 n + 2, hcoN n hnN, ?_⟩
    have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h0 | hpos
      · rw [h0]; norm_num; linarith
      · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
          (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Nat.sub_lt hpos Nat.zero_lt_one)
        have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
          calc ((Nat.clog 2 n - 1 : ℕ) : ℝ)
              = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
            _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by positivity)
                (by exact_mod_cast hlt.le)
        rw [Nat.cast_sub hpos] at hlog_lt
        push_cast at hlog_lt
        linarith
    have hle_cu : (Nat.clog 2 n + 2 : ℝ) ≤ (Real.logb 2 n) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : (4 : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
      nlinarith
    have hle_c : (Real.logb 2 n) ^ (3 : ℝ) ≤ (Real.logb 2 n) ^ max (N : ℝ) 4 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (le_trans (by norm_num : (3 : ℝ) ≤ 4) (le_max_right _ _))
    push_cast
    exact hle_cu.trans hle_c
  have hF_not_MA : Ffam ∉ MAcc k := by
    rintro ⟨C, hC1, hC⟩
    have hlim : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ C / x ^ δ) Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_rpow_atTop C hδ_pos |>.tendsto_div_nhds_zero
    have hlim_nat : Filter.Tendsto (fun n : ℕ => (Real.log n) ^ C / (n : ℝ) ^ δ)
        Filter.atTop (nhds 0) := hlim.comp tendsto_natCast_atTop_atTop
    have hpos_eps : 0 < c * (Real.log 2) ^ C :=
      mul_pos hc_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) C)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim_nat.eventually (gt_mem_nhds hpos_eps))
    let n := max (max M N) (Nat.ceil C + 2)
    have hnM : M ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hnN : N ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hnC : C < (n : ℝ) := by
      have : (Nat.ceil C + 2 : ℕ) ≤ n := le_max_right _ _
      have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have : (Nat.ceil C : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    obtain ⟨d, hd_le, hd_log⟩ := hC n hnC
    have hma_lb : c * (n : ℝ) ^ δ ≤ (d : ℝ) := hMA n hnN d hd_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogb_eq : (Real.logb 2 n) ^ C = (Real.log n) ^ C / (Real.log 2) ^ C := by
      rw [Real.logb, Real.div_rpow (Real.log_nonneg (by
        have : (2 : ℝ) ≤ (n : ℝ) := by
          have : (2 : ℕ) ≤ n := le_trans (Nat.le_add_left 2 _) (le_max_right _ _)
          exact_mod_cast this
        linarith)) hlog2_pos.le]
    have hbound_small := hM n hnM
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos (by
      have : (2 : ℕ) ≤ n := le_trans (Nat.le_add_left 2 _) (le_max_right _ _)
      exact_mod_cast (by omega : 0 < n)) δ
    have hlt_main : (Real.log n) ^ C < c * (Real.log 2) ^ C * (n : ℝ) ^ δ :=
      (div_lt_iff₀ hn_pos).mp hbound_small
    have hge_main : c * (Real.log 2) ^ C * (n : ℝ) ^ δ ≤ (Real.log n) ^ C := by
      have h1 : c * (n : ℝ) ^ δ ≤ (Real.log n) ^ C / (Real.log 2) ^ C := by
        rw [← hlogb_eq]; exact hma_lb.trans hd_log
      have h2 := (le_div_iff₀ (Real.rpow_pos_of_pos hlog2_pos C)).mp h1
      linarith
    linarith
  refine ⟨hF_coNP, hF_not_MA, fun hsub => hF_not_MA (hsub hF_coNP),
    fun heq => hF_not_MA (NPcc_subset_MAcc k (heq.symm ▸ hF_coNP)),
    fun hsub => hF_not_MA (BPPcc_subset_MAcc k (hsub hF_coNP))⟩

/-! ### Nondeterministic upper bound for `F_α` and Theorem 5.5 -/

/-- Efficient nondeterministic NOF protocol for `F_α(x, y₁, ..., y_k) = OR_m(x|_{α(y)})` (`k ≥ 1`):
guess an index `i < n` in `Nat.clog 2 n` bits; player `0` checks `i ∈ α(y)` (1 bit) and player `1`
outputs `x_i` (1 bit), giving total cost at most `Nat.clog 2 n + 2`. -/
theorem nondetComplexity_multipartyOR_le {k m n : ℕ} (hk : 1 ≤ k)
    (α : (Fin k → BitString n) → SizedSubset n m) :
    nondetComplexity (multipartyPatternFun α (orFun m)) ≤ Nat.clog 2 n + 2 := by
  let g := Nat.clog 2 n
  let eFin : BitString g ≃ Fin (2 ^ g) :=
    (Fintype.equivFin (BitString g)).trans (finCongr (card_bitString g))
  let dec (w : BitString g) : ℕ := (eFin w).val
  have hlt : n ≤ 2 ^ g := Nat.le_pow_clog one_lt_two n
  let p0 : Fin (k + 1) := 0
  let p1 : Fin (k + 1) := ⟨1, by omega⟩
  have hp01 : p1 ≠ p0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [p0, p1])
  let check0 (w : BitString g) (v : NOF.View (fun _ : Fin (k + 1) => BitString n) p0) : Bool :=
    if h : dec w < n then
      decide (⟨dec w, h⟩ ∈ (α fun j => v ⟨j.succ, Fin.succ_ne_zero j⟩).1)
    else false
  let check1 (w : BitString g) (v : NOF.View (fun _ : Fin (k + 1) => BitString n) p1) : Bool :=
    if h : dec w < n then v ⟨p0, hp01.symm⟩ ⟨dec w, h⟩ else false
  let Q : NondetProtocol (fun _ : Fin (k + 1) => BitString n) :=
    { guessBits := g
      commBits := 2
      proto := fun w =>
        NOF.Protocol.speak p0 (check0 w) (.output false)
          (NOF.Protocol.speak p1 (check1 w) (.output false) (.output true))
      depth_le := fun _ => by simp }
  have hQ : Q.Solves (multipartyPatternFun α (orFun m)) := by
    refine ⟨fun input htrue => ?_, fun input hfalse w => ?_⟩
    · rw [multipartyPatternFun_apply, orFun_eq_true_iff] at htrue
      obtain ⟨r, hr⟩ := htrue
      rw [restrictSubset_apply] at hr
      set idx : Fin n :=
        ((α fun j => input j.succ).1.orderEmbOfFin (α fun j => input j.succ).2) r
      have hidx_mem : idx ∈ (α fun j => input j.succ).1 :=
        Finset.orderEmbOfFin_mem _ _ r
      let w : BitString g := eFin.symm ⟨idx.val, lt_of_lt_of_le idx.isLt hlt⟩
      refine ⟨w, ?_⟩
      have hdec : dec w = idx.val := by simp [dec, w]
      have h0 : check0 w (NOF.view p0 input) = true := by
        simp [check0, hdec, idx.isLt, hidx_mem]
      have h1 : check1 w (NOF.view p1 input) = true := by
        simpa [check1, hdec, idx.isLt, p0] using hr
      simp [Q, h0, h1]
    · have hzero : restrictSubset (input 0) (α fun j => input j.succ) = 0 :=
        orFun_eq_false_iff.mp hfalse
      simp only [Q, NOF.Protocol.run_speak, NOF.Protocol.run_output]
      cases h0 : check0 w (NOF.view p0 input)
      · rfl
      · simp only [Bool.cond_true]
        have hltw : dec w < n := by
          by_contra hge
          simp [check0, hge] at h0
        have hmem : ⟨dec w, hltw⟩ ∈ (α fun j => input j.succ).1 := by
          simp only [check0, hltw, ↓reduceDIte, NOF.view] at h0
          exact of_decide_eq_true h0
        have hrange : (⟨dec w, hltw⟩ : Fin n) ∈
            Set.range ((α fun j => input j.succ).1.orderEmbOfFin (α fun j => input j.succ).2) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨r, hr⟩ := hrange
        have hbit : input 0 ⟨dec w, hltw⟩ = false := by
          have := congrFun hzero r
          rw [restrictSubset_apply, hr] at this
          simpa [Bool.zero_eq_false] using this
        have h1 : check1 w (NOF.view p1 input) = false := by
          simpa [check1, hltw, p0] using hbit
        simp [h1]
  exact (nondetComplexity_le_cost hQ).trans (by simp [Q, NondetProtocol.cost_eq_add, g])

/-- **Theorem 5.5** (`paper.md:451-486`): for every constant `ε > 0`, there exist constants
`c > 0`, `δ > 0`, and `N₀` such that for all `n ≥ N₀` and all `1 ≤ k ≤ (1 - ε) log₂ n`, there
exists `α : ({0, 1}^n)^k → binom([n], m)` whose `(k + 1)`-party function
`F_α(x, y₁, ..., y_k) = OR_m(x|_{α(y)})` satisfies
`N(F_α) ≤ Nat.clog 2 n + 2` and `MA(-F_α) ≥ c * n ^ δ`. -/
theorem theorem_5_5 {ε : ℝ} (hε : 0 < ε) :
    ∃ (c δ : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < δ ∧
      ∀ n ≥ N₀, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (1 - ε) * Real.logb 2 n →
        ∃ (F : (Fin (k + 1) → BitString n) → Bool),
          nondetComplexity F ≤ Nat.clog 2 n + 2 ∧
          ∀ cost : ℕ, maComplexityStd (fun x => !F x) ≤ cost → c * (n : ℝ) ^ δ ≤ (cost : ℝ) := by
  classical
  set γ : ℝ := min (ε / 4) (1 / 4)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by norm_num)
  have hγ_le_quarter : γ ≤ 1 / 4 := min_le_right _ _
  have h2γ_lt_ε : 2 * γ ≤ ε / 2 := by
    have : γ ≤ ε / 4 := min_le_left _ _
    linarith
  have hexp_pos : 0 < ε - 2 * γ := by linarith
  have hlim1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - 2 * γ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hlim2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim1.eventually_ge_atTop (16 * Real.exp 1))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim2.eventually_ge_atTop 1000)
  let N₀ := max (max N₁ N₂) 4
  refine ⟨1 / 600, γ / 4, N₀, by norm_num, by positivity, fun n hn k hk hk_ub => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set m : ℕ := Nat.floor ((n : ℝ) ^ γ)
  have hng_ge : (1000 : ℝ) ≤ (n : ℝ) ^ γ := hN₂ n hn2
  have hm_ge : 1000 ≤ m := Nat.le_floor hng_ge
  have hm_le_ng : (m : ℝ) ≤ (n : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hm_ge_half : (n : ℝ) ^ γ / 2 ≤ (m : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ γ)
    linarith
  have h2k_le : (2 : ℝ) ^ k ≤ (n : ℝ) ^ (1 - ε) := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ ((1 - ε) * Real.logb 2 n) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hk_ub
      _ = ((2 : ℝ) ^ Real.logb 2 n) ^ (1 - ε) := by
          rw [mul_comm, Real.rpow_mul zero_le_two]
      _ = (n : ℝ) ^ (1 - ε) := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
  have hcond : 16 * Real.exp 1 * (m : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ (n : ℝ) := by
    have h1 : 16 * Real.exp 1 ≤ (n : ℝ) ^ (ε - 2 * γ) := hN₁ n hn1
    have h2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * γ) := by
      calc (m : ℝ) ^ 2 ≤ ((n : ℝ) ^ γ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_ng 2
        _ = (n : ℝ) ^ (2 * γ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; ring_nf
    calc 16 * Real.exp 1 * (m : ℝ) ^ 2 * (2 : ℝ) ^ k
        ≤ (n : ℝ) ^ (ε - 2 * γ) * (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (1 - ε) := by gcongr
      _ = (n : ℝ) ^ ((ε - 2 * γ) + 2 * γ + (1 - ε)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) := by norm_num
  have hm_lt_n : m < n := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have h32m : 32 * (m : ℝ) ≤ 16 * Real.exp 1 * (m : ℝ) ^ 2 := by nlinarith
    have h32m2k : 32 * (m : ℝ) ≤ 16 * Real.exp 1 * (m : ℝ) ^ 2 * (2 : ℝ) ^ k := by nlinarith
    have : (m : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨ψ, hψ_norm, hψ_four, _, hψ0⟩ := theorem_5_1 (m := m) (by omega)
  obtain ⟨h, μ, hdecomp, hμ_eq, hsign0⟩ := exists_sign_pmf_of_sum_abs_eq_one hψ_norm
  set d := approxDegreeSign (1 / 3) (fun z => signVal (orFun m z))
  have hns : m ≤ 6 * d ^ 2 := card_le_six_mul_approxDegreeSign_or_sq m
  have hd_ge12 : 12 ≤ d := by
    by_contra hlt
    have : d ≤ 11 := by omega
    have : 6 * d ^ 2 ≤ 6 * 11 ^ 2 := by nlinarith
    omega
  have h52 := theorem_5_2 hm_lt_n hcond ψ h μ hψ_norm hdecomp hψ_four
  have : Nonempty (SizedSubset n m) :=
    let ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (n := m) (s := (univ : Finset (Fin n)))
      (by simpa using hm_lt_n.le)
    ⟨⟨S, hS⟩⟩
  have hex_α : ∃ α : (Fin k → BitString n) → SizedSubset n m,
      NOF.discrepancy (multipartyPatternDist α μ hm_lt_n.le) (multipartyPatternFun α h) ^ (2 ^ k) ≤
        𝔼 β : (Fin k → BitString n) → SizedSubset n m,
          NOF.discrepancy (multipartyPatternDist β μ hm_lt_n.le)
            (multipartyPatternFun β h) ^ (2 ^ k) := by
    by_contra hall
    push Not at hall
    let f : ((Fin k → BitString n) → SizedSubset n m) → ℝ := fun β =>
      NOF.discrepancy (multipartyPatternDist β μ hm_lt_n.le) (multipartyPatternFun β h) ^ (2 ^ k)
    set E := 𝔼 β, f β
    have hcard_pos : (0 : ℝ) < (Fintype.card ((Fin k → BitString n) → SizedSubset n m) : ℝ) := by
      positivity
    have hsum_gt : ∑ _α : (Fin k → BitString n) → SizedSubset n m, E < ∑ α, f α :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty fun α _ => hall α
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum_gt
    have hE_eq : E * (Fintype.card ((Fin k → BitString n) → SizedSubset n m) : ℝ) = ∑ α, f α := by
      simp only [E, Fintype.expect_eq_sum_div_card]
      exact div_mul_cancel₀ _ hcard_pos.ne'
    linarith
  obtain ⟨α, hα_le⟩ := hex_α
  have hdisc_pow : NOF.discrepancy (multipartyPatternDist α μ hm_lt_n.le)
      (multipartyPatternFun α h) ^ (2 ^ k) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) :=
    hα_le.trans h52
  have hd_le_m : d ≤ m := by
    refine approxDegreeSign_le_of_mem_lowDegree (p := fun z => signVal (orFun m z)) ?_
      (fun _ => by norm_num)
    simpa [Fintype.card_fin] using mem_lowDegree_self (fun z => signVal (orFun m z))
  have hd2k_le : (d : ℝ) * (2 : ℝ) ^ k ≤ (n : ℝ) / 2 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hdm : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd_le_m
    have h2k0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have h1 : 32 * (m : ℝ) ≤ 16 * Real.exp 1 * (m : ℝ) ^ 2 := by nlinarith only [he2, hm1]
    have h2 : 32 * (m : ℝ) * (2 : ℝ) ^ k ≤ 16 * Real.exp 1 * (m : ℝ) ^ 2 * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right h1 h2k0
    have h3 : (d : ℝ) * (2 : ℝ) ^ k ≤ (m : ℝ) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hdm h2k0
    linarith
  have hdisc_pow2 : NOF.discrepancy (multipartyPatternDist α μ hm_lt_n.le)
      (multipartyPatternFun α h) ^ (2 ^ k) ≤
      (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 2) := by
    have hcmp : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by
      have hcast : (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) =
          (2 : ℝ) ^ (-(d : ℝ) * (2 : ℝ) ^ k + 1) := by
        rw [← Real.rpow_intCast 2]; push_cast; rfl
      rw [hcast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hadd : (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) +
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) =
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 2) := by
      calc (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) + (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 1) := by ring
        _ = (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 2) := by
            rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    linarith
  have hdisc_le : NOF.discrepancy (multipartyPatternDist α μ hm_lt_n.le)
      (multipartyPatternFun α h) ≤ (2 : ℝ) ^ (-(d : ℤ) + 2) := by
    have h2k_pos : (0 : ℕ) < 2 ^ k := Nat.two_pow_pos k
    have hrhs_pow : ((2 : ℝ) ^ (-(d : ℤ) + 2)) ^ (2 ^ k) ≥
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ k + 2) := by
      rw [← zpow_natCast ((2 : ℝ) ^ (-(d : ℤ) + 2)), ← zpow_mul]
      refine zpow_le_zpow_right₀ one_le_two ?_
      have h2k_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast Nat.one_le_two_pow
      push_cast
      nlinarith
    have hD0 : 0 ≤ NOF.discrepancy (multipartyPatternDist α μ hm_lt_n.le)
        (multipartyPatternFun α h) := NOF.discrepancy_nonneg
    have hR0 : 0 ≤ (2 : ℝ) ^ (-(d : ℤ) + 2) := by positivity
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hR0 h2k_pos.ne'
    linarith
  set F := multipartyPatternFun α (orFun m)
  set H := multipartyPatternFun α h
  set P := multipartyPatternDist α μ hm_lt_n.le
  have hh0 : h 0 = false := hsign0 0 (by linarith)
  have hα_eq : jointProb P F H false false = ψ 0 := by
    rw [jointProb_multipartyPattern]
    have hfilt : (univ.filter fun z : BitString m => orFun m z = false ∧ h z = false) = {0} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton, orFun_eq_false_iff]
      exact ⟨And.left, fun hz => ⟨hz, hz ▸ hh0⟩⟩
    rw [hfilt, sum_singleton, hμ_eq, abs_of_pos (by linarith)]
  have hβ_eq : jointProb P F H false true = 0 := by
    rw [jointProb_multipartyPattern]
    have hfilt : (univ.filter fun z : BitString m => orFun m z = false ∧ h z = true) = ∅ := by
      ext z
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, orFun_eq_false_iff]
      rintro ⟨rfl, ht⟩
      simp [hh0] at ht
    rw [hfilt, sum_empty]
  refine ⟨F, nondetComplexity_multipartyOR_le hk α, fun cost hcost => ?_⟩
  have hD_pos : 0 < NOF.discrepancy P H := by
    have hpt_disc : (P (fun _ => 0)).toReal ≤ NOF.discrepancy P H := by
      let φ : ∀ i : Fin (k + 1), NOF.View (fun _ : Fin (k + 1) => BitString n) i → Bool :=
        fun _ v => decide (∀ j, v j = 0)
      have hcyl : (univ.filter fun x : Fin (k + 1) → BitString n =>
          x ∈ NOF.cylinderIntersection φ) = {fun _ => 0} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, NOF.mem_cylinderIntersection, mem_singleton,
          φ, decide_eq_true_eq]
        constructor
        · intro hx
          funext i
          have hex_ne : ∃ j : Fin (k + 1), j ≠ i := by
            by_cases hi : i = 0
            · exact ⟨⟨1, by omega⟩,
              by subst hi; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
            · exact ⟨0, Ne.symm hi⟩
          obtain ⟨j, hji⟩ := hex_ne
          exact hx j ⟨i, hji.symm⟩
        · rintro rfl _ _; rfl
      have h := NOF.abs_sum_le_discrepancy P H φ
      rw [hcyl, sum_singleton, abs_mul, abs_signVal, mul_one,
        abs_of_nonneg ENNReal.toReal_nonneg] at h
      exact h
    have hP0_pos : 0 < (P (fun _ => 0)).toReal := by
      rw [multipartyPatternDist_toReal]
      have hrest : restrictSubset (0 : BitString n) (α fun _ => 0) = 0 := by funext i; rfl
      rw [hrest, hμ_eq, abs_of_pos (by linarith)]
      positivity
    linarith
  have hma := corollary_4_2_ma F H P (by rw [hα_eq]; linarith)
    (by rw [hβ_eq, zero_add]; exact hD_pos) hcost
  set Q := Real.logb 2 (jointProb P F H false false / (jointProb P F H false true +
    NOF.discrepancy P H))
  have hQ_ge : (d : ℝ) - 5 ≤ Q := by
    have hratio : (2 : ℝ) ^ ((d : ℤ) - 5) ≤
        jointProb P F H false false / (jointProb P F H false true + NOF.discrepancy P H) := by
      rw [hα_eq, hβ_eq, zero_add, le_div_iff₀ hD_pos]
      calc (2 : ℝ) ^ ((d : ℤ) - 5) * NOF.discrepancy P H
          ≤ (2 : ℝ) ^ ((d : ℤ) - 5) * (2 : ℝ) ^ (-(d : ℤ) + 2) :=
            mul_le_mul_of_nonneg_left hdisc_le (by positivity)
        _ = (2 : ℝ) ^ (-3 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; congr 1; ring
        _ = 1 / 8 := by norm_num
        _ ≤ ψ 0 := by linarith
    calc (d : ℝ) - 5 = ((d : ℤ) - 5 : ℤ) := by push_cast; ring
      _ = Real.logb 2 ((2 : ℝ) ^ ((d : ℤ) - 5)) := by
          rw [Real.logb, Real.log_zpow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
      _ ≤ Q := Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
  have hL_le4 : Real.logb 2 (2 / jointProb P F H false false) ≤ 4 := by
    have hle16 : 2 / jointProb P F H false false ≤ (2 : ℝ) ^ 4 := by
      rw [hα_eq, div_le_iff₀ (by linarith)]; norm_num; linarith
    calc Real.logb 2 (2 / jointProb P F H false false)
        ≤ Real.logb 2 ((2 : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le one_lt_two (by rw [hα_eq]; positivity) hle16
      _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  have hd_ge_half : (d : ℝ) / 2 ≤ Q := by
    have : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge12
    linarith
  have hQ0 : 0 ≤ Q := by
    have : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge12
    linarith
  have hsqrtQ_ge : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) ≤ Real.sqrt Q / 7 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
    refine Real.le_sqrt_of_sq_le ?_
    have hpow4 : ((n : ℝ) ^ (γ / 4)) ^ 4 = (n : ℝ) ^ γ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; ring_nf
    have hsq_ge : (m : ℝ) / 6 ≤ (d : ℝ) ^ 2 := by
      have hnsR : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
      linarith
    have hQ_sq : (m : ℝ) / 24 ≤ Q ^ 2 := by
      have h1 : ((d : ℝ) / 2) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd_ge_half 2
      linarith
    have hng_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
    have h4_le : ((1 / 600 * (n : ℝ) ^ (γ / 4) * 7) ^ 2) ^ 2 ≤ Q ^ 2 := by
      calc ((1 / 600 * (n : ℝ) ^ (γ / 4) * 7) ^ 2) ^ 2
          = (7 / 600 : ℝ) ^ 4 * ((n : ℝ) ^ (γ / 4)) ^ 4 := by ring
        _ = (7 / 600 : ℝ) ^ 4 * (n : ℝ) ^ γ := by rw [hpow4]
        _ ≤ (1 / 48 : ℝ) * (n : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right (by norm_num) hng_pos.le
        _ = (n : ℝ) ^ γ / 48 := by ring
        _ ≤ (m : ℝ) / 24 := by linarith
        _ ≤ Q ^ 2 := hQ_sq
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hQ0 (by norm_num : 2 ≠ 0)
    linarith
  have hlinQ_ge : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) ≤
      Q / (38 * Real.logb 2 (2 / jointProb P F H false false)) := by
    have hL_pos : 0 < Real.logb 2 (2 / jointProb P F H false false) := by
      have hα_le1 : jointProb P F H false false ≤ 1 := jointProb_le_one P F H false false
      have h2ge : (2 : ℝ) ≤ 2 / jointProb P F H false false := by
        rw [le_div_iff₀ (by rw [hα_eq]; linarith)]; linarith
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (2 / jointProb P F H false false) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) h2ge
    rw [le_div_iff₀ (by positivity)]
    have hQ_ge_half_sqrt : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4) ≤ Q := by
      have hpow4 : ((n : ℝ) ^ (γ / 4)) ^ 4 = (n : ℝ) ^ γ := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; ring_nf
      have hng4_ge : (5 : ℝ) ≤ (n : ℝ) ^ (γ / 4) := by
        have h54 : (5 : ℝ) ^ 4 ≤ ((n : ℝ) ^ (γ / 4)) ^ 4 := by rw [hpow4]; linarith
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 4 ≠ 0)
        linarith
      have hQ_sq : (n : ℝ) ^ γ / 48 ≤ Q ^ 2 := by
        have hsq_ge : (m : ℝ) / 6 ≤ (d : ℝ) ^ 2 := by
          have hnsR : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
          linarith
        have h1 : ((d : ℝ) / 2) ^ 2 ≤ Q ^ 2 :=
          pow_le_pow_left₀ (by positivity) hd_ge_half 2
        linarith
      have hsq_cmp : ((1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4)) ^ 2 ≤ (n : ℝ) ^ γ / 48 := by
        have h25 : (25 : ℝ) ≤ ((n : ℝ) ^ (γ / 4)) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hng4_ge 2
          linarith
        have h1 : ((1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4)) ^ 2 =
            (152 / 600 : ℝ) ^ 2 * ((n : ℝ) ^ (γ / 4)) ^ 2 := by ring
        have h2 : (n : ℝ) ^ γ / 48 = (((n : ℝ) ^ (γ / 4)) ^ 2 * ((n : ℝ) ^ (γ / 4)) ^ 2) / 48 := by
          rw [← pow_add, hpow4]
        rw [h1, h2]
        have h3 : (152 / 600 : ℝ) ^ 2 ≤ ((n : ℝ) ^ (γ / 4)) ^ 2 / 48 := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((n : ℝ) ^ (γ / 4)))
        linarith
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt hQ0 (by norm_num : 2 ≠ 0)
      linarith
    have hmul : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) *
        (38 * Real.logb 2 (2 / jointProb P F H false false)) ≤
        (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4) := by gcongr
    exact hmul.trans hQ_ge_half_sqrt
  exact (le_min hsqrtQ_ge hlinQ_ge).trans hma

/-- **Theorem 5.5 (complexity class corollary)** (`paper.md:467`): for any `ε > 0` and any player
count function `k : ℕ → ℕ` with `2 ≤ k(n)` and `k(n) ≤ (1 - ε) log₂ n` for all sufficiently large
`n`, `coNP_k^{cc} ⊈ MA_k^{cc}` and `NP_k^{cc} ≠ coNP_k^{cc}`. -/
theorem theorem_5_5_classes {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ)
    (hk_lo : ∃ N₁, ∀ n ≥ N₁, 2 ≤ k n)
    (hk_hi : ∃ N₂, ∀ n ≥ N₂, (k n : ℝ) ≤ (1 - ε) * Real.logb 2 n) :
    ¬ (coNPcc k ⊆ MAcc k) ∧ NPcc k ≠ coNPcc k := by
  classical
  obtain ⟨c, δ, N₀, hc_pos, hδ_pos, h55⟩ := theorem_5_5 hε
  obtain ⟨N₁, hN₁⟩ := hk_lo
  obtain ⟨N₂, hN₂⟩ := hk_hi
  let N := max (max N₀ N₁) (max N₂ 4)
  have hex (n : ℕ) (hn : N ≤ n) :
      ∃ F : (Fin (k n) → BitString n) → Bool,
        coNondetComplexity F ≤ Nat.clog 2 n + 2 ∧
        ∀ cost : ℕ, maComplexityStd F ≤ cost → c * (n : ℝ) ^ δ ≤ (cost : ℝ) := by
    have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hk2 : 2 ≤ k n := hN₁ n hn1
    have hk_sub : 1 ≤ k n - 1 := by omega
    have hk_sub_ub : ((k n - 1 : ℕ) : ℝ) ≤ (1 - ε) * Real.logb 2 n := by
      have : ((k n - 1 : ℕ) : ℝ) ≤ (k n : ℝ) := by exact_mod_cast Nat.sub_le (k n) 1
      exact this.trans (hN₂ n hn2)
    obtain ⟨F0, hN_F0, hMA_F0⟩ := h55 n hn0 (k n - 1) hk_sub hk_sub_ub
    let e : Fin (k n) ≃ Fin ((k n - 1) + 1) := finCongr (by omega)
    let F : (Fin (k n) → BitString n) → Bool := fun x => !F0 (fun i => x (e.symm i))
    have hcoN : coNondetComplexity F ≤ Nat.clog 2 n + 2 := by
      have hneg : (fun x => !F x) = fun x => F0 (fun i => x (e.symm i)) := by
        funext x; simp [F]
      rw [coNondetComplexity_eq, hneg]
      exact (nondetComplexity_reindex_le e F0).trans hN_F0
    have hMA : ∀ cost : ℕ, maComplexityStd F ≤ cost → c * (n : ℝ) ^ δ ≤ (cost : ℝ) := by
      intro cost hcost
      refine hMA_F0 cost (le_trans ?_ hcost)
      have hF_rew : (fun x => !F0 x) = fun x => F (fun i => x (e.symm.symm i)) := by
        funext x; simp [F]
      rw [hF_rew]
      exact maComplexity_reindex_le (1 / 3) e.symm F
    exact ⟨F, hcoN, hMA⟩
  let Ffam : CommFamily k := fun n =>
    if hn : N ≤ n then (hex n hn).choose else fun _ => false
  have hsep := coNP_not_subset_MA_of_poly_lb hc_pos hδ_pos Ffam
    (fun n hn => by simpa [Ffam, hn] using (hex n hn).choose_spec.1)
    (fun n hn cost hcost => (hex n hn).choose_spec.2 cost (by simpa [Ffam, hn] using hcost))
  exact ⟨hsep.2.2.1, hsep.2.2.2.1⟩

end Papers.toc_v006a010
