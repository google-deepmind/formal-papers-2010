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

public import CslibFrontier.Computability.Communication.Discrepancy
public import Mathlib.Data.Finset.Piecewise
public import Papers.toc_v006a010.Defs
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty Discrepancy, Generalized Discrepancy, and Nondeterministic / MA Criteria

This module formalizes Sections 3.0–3.1 and Section 4 of Gavinsky and Sherstov (2010):

## Main results

* `Papers.«toc-v006a010».theorem_3_1`: the Babai–Nisan–Szegedy / Chung / Raz cube bound for
  arbitrary input distributions with exponent `2 ^ (k - 1)` (`paper.md:127-131`).
* `Papers.«toc-v006a010».theorem_3_2`: the multiparty discrepancy method (`paper.md:137-141`).
* `Papers.«toc-v006a010».theorem_3_3`: the two-party generalized discrepancy method
  (`paper.md:151-155`).
* `Papers.«toc-v006a010».theorem_3_4`: the multiparty generalized discrepancy method
  (`paper.md:179-183`).
* `Papers.«toc-v006a010».theorem_4_1_nondet`, `Papers.«toc-v006a010».theorem_4_1_ma`:
  the new generalized-discrepancy criteria for nondeterministic and Merlin–Arthur multiparty
  communication complexity (`paper.md:272-296`).
* `Papers.«toc-v006a010».corollary_4_2_nondet`, `Papers.«toc-v006a010».corollary_4_2_ma`:
  the negated-function form of Theorem 4.1 (`paper.md:330-347`).
* `Papers.«toc-v006a010».theorem_4_3`: the per-input variable-error generalized discrepancy
  criterion (`paper.md:350-354`).
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### Helper lemmas for expectations over discrete distributions -/

section PMFHelpers

private theorem summable_pmf_mul_of_bdd {α : Type*} (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (hB : ∀ a, |f a| ≤ B) : Summable fun a => (μ a).toReal * f a := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB μ.support_nonempty.choose)
  refine Summable.of_norm_bounded (g := fun a => (μ a).toReal * B)
    ((Cslib.Probability.PMF.summable_toReal μ).mul_right B) fun a => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hB a) ENNReal.toReal_nonneg

private theorem toOuterMeasure_toReal_eq_tsum_ite {α : Type*} (μ : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (μ.toOuterMeasure s).toReal = ∑' a, (μ a).toReal * if a ∈ s then (1 : ℝ) else 0 := by
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun a => ?_
    by_cases ha : a ∈ s <;> simp [ha]
  · intro a
    by_cases ha : a ∈ s
    · simpa [ha] using μ.apply_ne_top a
    · simp [ha]

private theorem tsum_pmf_mul_le {α : Type*} (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (hbdd : ∃ C, ∀ a, |f a| ≤ C) (h : ∀ a ∈ μ.support, f a ≤ B) :
    ∑' a, (μ a).toReal * f a ≤ B := by
  obtain ⟨C, hC⟩ := hbdd
  have hsum_f := summable_pmf_mul_of_bdd μ hC
  have hsum_B : Summable fun a => (μ a).toReal * B :=
    (Cslib.Probability.PMF.summable_toReal μ).mul_right B
  calc ∑' a, (μ a).toReal * f a
      ≤ ∑' a, (μ a).toReal * B := by
        refine hsum_f.tsum_le_tsum (fun a => ?_) hsum_B
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
        · simp [(μ.apply_eq_zero_iff a).mpr ha]
    _ = B := by rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]

private theorem tsum_pmf_mul_sub_ge {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : ∃ C, ∀ a, |f a| ≤ C) (hg : ∃ C, ∀ a, |g a| ≤ C)
    (h : ∀ a, g a ≤ f a) :
    ∑' a, (μ a).toReal * g a ≤ ∑' a, (μ a).toReal * f a := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  exact (summable_pmf_mul_of_bdd μ hCg).tsum_le_tsum
    (fun a => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)
    (summable_pmf_mul_of_bdd μ hCf)

end PMFHelpers

/-! ### Theorem 3.1: Non-uniform BNS–Chung–Raz cube bound -/

section CubeBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

omit [Fintype ι] [∀ i, Fintype (X i)] in
private theorem piecewise_update_update {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i)
    (c d : X j) : S.piecewise (update b j d) (update a j c) = update (S.piecewise b a) j c := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hj]
  · by_cases hi : i ∈ S <;> simp [hi, hij]

omit [Fintype ι] [∀ i, Fintype (X i)] in
private theorem piecewise_insert_update_update {S : Finset ι} {j : ι} (hj : j ∉ S)
    (a b : ∀ i, X i) (c d : X j) :
    (insert j S).piecewise (update b j d) (update a j c) = update (S.piecewise b a) j d := by
  rw [piecewise_insert, piecewise_update_update hj, update_idem, update_self]

/-- Core `2 ^ #T`-exponent cube lemma separating a distinguished last player `last ∉ T`:
eliminating each player `i ∈ T` by Cauchy–Schwarz while keeping `last` inside the absolute value
gives the `2 ^ (k - 1)` form of BNS–Chung–Raz. -/
theorem abs_pow_expect_mul_prod_le_last [∀ i, Nonempty (X i)] (last : ι) (T : Finset ι)
    (hlast : last ∉ T) (ψ : (∀ i, X i) → ℝ) (g : ι → (∀ i, X i) → ℝ)
    (hg : ∀ i ∈ insert last T, ∀ x (e : X i), g i (update x i e) = g i x)
    (hg1 : ∀ i ∈ insert last T, ∀ x, |g i x| ≤ 1) :
    |𝔼 x, ψ x * g last x * ∏ i ∈ T, g i x| ^ (2 ^ #T) ≤
      𝔼 a, 𝔼 b, |𝔼 c : X last, ∏ S ∈ T.powerset, ψ (update (S.piecewise b a) last c)| := by
  induction T using Finset.induction_on generalizing ψ g with
  | empty =>
    simp only [card_empty, pow_zero, pow_one, prod_empty, mul_one, powerset_empty, prod_singleton,
      piecewise_empty]
    have hres : 𝔼 x, ψ x * g last x =
        𝔼 a, g last a * 𝔼 c : X last, ψ (update a last c) := by
      rw [← Fintype.expect_expect_update_pi _ last]
      refine Finset.expect_congr rfl fun a _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun c _ => ?_
      rw [hg last (mem_insert_self last ∅) a c, mul_comm]
    rw [hres]
    simp_rw [Finset.expect_const univ_nonempty]
    refine (abs_expect_le _ _).trans (Finset.expect_le_expect fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg1 last (mem_insert_self last ∅) a)
  | @insert j T hj ih =>
    have hj_ne : j ≠ last := fun h => hlast (h ▸ mem_insert_self j T)
    have hlastT : last ∉ T := fun h => hlast (mem_insert_of_mem h)
    rw [card_insert_of_notMem hj, pow_succ', pow_mul, sq_abs]
    have hres : 𝔼 x, ψ x * g last x * ∏ i ∈ insert j T, g i x =
        𝔼 x, g j x * 𝔼 c : X j,
          ψ (update x j c) * g last (update x j c) * ∏ i ∈ T, g i (update x j c) := by
      rw [← Fintype.expect_expect_update_pi _ j]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun c _ => ?_
      rw [prod_insert hj, hg j (mem_insert_of_mem (mem_insert_self j T)) x c]
      ring
    have hcs : (𝔼 x, ψ x * g last x * ∏ i ∈ insert j T, g i x) ^ 2 ≤
        𝔼 x, (𝔼 c : X j,
          ψ (update x j c) * g last (update x j c) * ∏ i ∈ T, g i (update x j c)) ^ 2 := by
      rw [hres]
      refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) ?_
      refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hg1 j (mem_insert_of_mem (mem_insert_self j T)) x)
    have hexp : 𝔼 x, (𝔼 c : X j,
          ψ (update x j c) * g last (update x j c) * ∏ i ∈ T, g i (update x j c)) ^ 2 =
        𝔼 c : X j, 𝔼 d : X j, 𝔼 x,
          (ψ (update x j c) * ψ (update x j d)) *
          (g last (update x j c) * g last (update x j d)) *
          ∏ i ∈ T, (g i (update x j c) * g i (update x j d)) := by
      calc _ = 𝔼 x, 𝔼 c : X j, 𝔼 d : X j,
            (ψ (update x j c) * ψ (update x j d)) *
            (g last (update x j c) * g last (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d)) := by
            refine Finset.expect_congr rfl fun x _ => ?_
            rw [sq, Fintype.expect_mul_expect]
            refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
            rw [prod_mul_distrib]; ring
        _ = 𝔼 c : X j, 𝔼 x, 𝔼 d : X j,
            (ψ (update x j c) * ψ (update x j d)) *
            (g last (update x j c) * g last (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d)) := Finset.expect_comm _ _ _
        _ = _ := Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _
    have hih (c d : X j) :
        |𝔼 x, (ψ (update x j c) * ψ (update x j d)) *
            (g last (update x j c) * g last (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))| ^ (2 ^ #T) ≤
          𝔼 a, 𝔼 b, |𝔼 e : X last, ∏ S ∈ T.powerset,
            (ψ (update (update (S.piecewise b a) last e) j c) *
              ψ (update (update (S.piecewise b a) last e) j d))| := by
      refine ih hlastT (fun x => ψ (update x j c) * ψ (update x j d))
        (fun i x => g i (update x j c) * g i (update x j d)) (fun i hi x e => ?_)
        (fun i hi x => ?_)
      · have hi_mem : i ∈ insert last (insert j T) := by
          rcases mem_insert.mp hi with rfl | hiT
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_of_mem hiT)
        have hij : i ≠ j := by
          rcases mem_insert.mp hi with rfl | hiT
          · exact hj_ne.symm
          · exact fun h => hj (h ▸ hiT)
        rw [update_comm hij e c x, update_comm hij e d x, hg i hi_mem, hg i hi_mem]
      · have hi_mem : i ∈ insert last (insert j T) := by
          rcases mem_insert.mp hi with rfl | hiT
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_of_mem hiT)
        rw [abs_mul]
        have h1 := hg1 i hi_mem
        exact (mul_le_mul (h1 _) (h1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hcube : 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, |𝔼 e : X last, ∏ S ∈ T.powerset,
          (ψ (update (update (S.piecewise b a) last e) j c) *
            ψ (update (update (S.piecewise b a) last e) j d))| =
        𝔼 a, 𝔼 b, |𝔼 e : X last,
          ∏ S ∈ (insert j T).powerset, ψ (update (S.piecewise b a) last e)| := by
      symm
      calc _ = 𝔼 a, 𝔼 c : X j, 𝔼 b, 𝔼 d : X j, |𝔼 e : X last, ∏ S ∈ (insert j T).powerset,
            ψ (update (S.piecewise (update b j d) (update a j c)) last e)| := by
            rw [← Fintype.expect_expect_update_pi _ j]
            refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun c _ => ?_
            exact (Fintype.expect_expect_update_pi _ j).symm
        _ = 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, |𝔼 e : X last, ∏ S ∈ (insert j T).powerset,
            ψ (update (S.piecewise (update b j d) (update a j c)) last e)| := by
            rw [Finset.expect_comm]
            refine Finset.expect_congr rfl fun c _ => ?_
            rw [Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _, Finset.expect_comm]
        _ = _ := by
            refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
            refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
            congr 1
            refine Finset.expect_congr rfl fun e _ => ?_
            rw [prod_powerset_insert hj, ← prod_mul_distrib]
            refine prod_congr rfl fun S hS => ?_
            have hjS : j ∉ S := fun h => hj (mem_powerset.mp hS h)
            rw [piecewise_update_update hjS, piecewise_insert_update_update hjS,
              update_comm hj_ne.symm e c, update_comm hj_ne.symm e d]
    have hpow_le (u : ℝ) : u ^ (2 ^ #T) ≤ |u| ^ (2 ^ #T) := by
      rcases Nat.eq_zero_or_pos #T with h0 | hpos
      · simp [h0, le_abs_self]
      · rw [((Nat.even_pow' hpos.ne').mpr even_two).pow_abs]
    calc ((𝔼 x, ψ x * g last x * ∏ i ∈ insert j T, g i x) ^ 2) ^ (2 ^ #T)
        ≤ (𝔼 c : X j, 𝔼 d : X j, 𝔼 x,
            (ψ (update x j c) * ψ (update x j d)) *
            (g last (update x j c) * g last (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))) ^ (2 ^ #T) :=
          hexp ▸ pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ ≤ 𝔼 c : X j, 𝔼 d : X j, (𝔼 x,
            (ψ (update x j c) * ψ (update x j d)) *
            (g last (update x j c) * g last (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))) ^ (2 ^ #T) := by
          refine (pow_two_pow_expect_le_expect_pow_two_pow _ _ _).trans ?_
          exact Finset.expect_le_expect fun c _ => pow_two_pow_expect_le_expect_pow_two_pow _ _ _
      _ ≤ 𝔼 c : X j, 𝔼 d : X j, |𝔼 x,
            (ψ (update x j c) * ψ (update x j d)) *
            (g last (update x j c) * g last (update x j d)) *
            ∏ i ∈ T, (g i (update x j c) * g i (update x j d))| ^ (2 ^ #T) :=
          Finset.expect_le_expect fun c _ => Finset.expect_le_expect fun d _ => hpow_le _
      _ ≤ 𝔼 c : X j, 𝔼 d : X j, 𝔼 a, 𝔼 b, |𝔼 e : X last, ∏ S ∈ T.powerset,
            (ψ (update (update (S.piecewise b a) last e) j c) *
              ψ (update (update (S.piecewise b a) last e) j d))| :=
          Finset.expect_le_expect fun c _ => Finset.expect_le_expect fun d _ => hih c d
      _ = _ := hcube

/-- **Theorem 3.1** (Babai–Nisan–Szegedy, Chung, Raz; `paper.md:127-131`): for any Boolean
function `F` and distribution `μ` on `∀ i, X i`, setting `ψ x = signVal (F x) * μ(x)` and fixing
a last player `last : ι`,
`(disc_μ(F) / ∏ i, |X i|) ^ (2 ^ (|ι| - 1)) ≤
  𝔼_{a, b} |𝔼_{c : X last} ∏_S ψ(update (S.piecewise b a) last c)|`. -/
theorem theorem_3_1 [∀ i, Nonempty (X i)] (last : ι) (F : (∀ i, X i) → Bool)
    (μ : PMF (∀ i, X i)) :
    (NOF.discrepancy μ F / (Fintype.card (∀ i, X i) : ℝ)) ^ (2 ^ (Fintype.card ι - 1)) ≤
      𝔼 a, 𝔼 b, |𝔼 c : X last,
        ∏ S ∈ (univ.erase last).powerset,
          (signVal (F (update (S.piecewise b a) last c)) *
            (μ (update (S.piecewise b a) last c)).toReal)| := by
  obtain ⟨φ, hφ⟩ := NOF.exists_abs_sum_eq_discrepancy μ F
  set ψ : (∀ i, X i) → ℝ := fun x => signVal (F x) * (μ x).toReal
  set g : ι → (∀ i, X i) → ℝ := fun i x => if φ i (NOF.view i x) = true then 1 else 0
  have hsum : (∑ x with x ∈ NOF.cylinderIntersection φ, (μ x).toReal * signVal (F x)) /
        (Fintype.card (∀ i, X i) : ℝ) =
      𝔼 x, ψ x * g last x * ∏ i ∈ univ.erase last, g i x := by
    rw [Fintype.expect_eq_sum_div_card, sum_filter]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have hprod : g last x * ∏ i ∈ univ.erase last, g i x = ∏ i, g i x :=
      Finset.mul_prod_erase univ (fun i => g i x) (mem_univ last)
    rw [mul_assoc, hprod]
    by_cases hx : x ∈ NOF.cylinderIntersection φ
    · simp only [hx, ↓reduceIte]
      rw [prod_eq_one fun i _ => ite_eq_left (NOF.mem_cylinderIntersection.mp hx i)]
      simp [ψ, mul_comm]
    · simp only [hx, ↓reduceIte]
      obtain ⟨i, hi⟩ := not_forall.mp (NOF.mem_cylinderIntersection.not.mp hx)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
  have hcard : #(univ.erase last) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ last), card_univ]
  have hdiv : NOF.discrepancy μ F / (Fintype.card (∀ i, X i) : ℝ) =
      |𝔼 x, ψ x * g last x * ∏ i ∈ univ.erase last, g i x| := by
    rw [← hsum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (∀ i, X i)), hφ]
  rw [hdiv, ← hcard]
  exact abs_pow_expect_mul_prod_le_last last (univ.erase last) (notMem_erase last univ) ψ g
    (fun i _ x e => by simp [g, NOF.view_update_self])
    (fun i _ x => by simp only [g]; split_ifs <;> norm_num)

end CubeBound

/-! ### Theorem 3.2: Discrepancy method -/

section DiscrepancyMethod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- **Theorem 3.2** (Discrepancy method; `paper.md:137-141`): for any Boolean function `F`,
distribution `μ`, and `0 < γ ≤ 1`,
`D_{1/2 - γ/2}^μ(F) ≤ R_{1/2 - γ/2}(F)` and every deterministic protocol with distributional error
at most `1/2 - γ/2` (hence every public-coin protocol with error `1/2 - γ/2`) has cost at least
`log₂(γ / disc_μ(F))`. -/
theorem theorem_3_2_distributional_le_randomized (F : (∀ i, X i) → Bool)
    (μ : PMF (∀ i, X i)) (γ : ℝ) :
    NOF.Protocol.distributionalComplexity (1 / 2 - γ / 2) (fun x b => F x = b) μ ≤
      NOF.PublicCoin.ecomplexityFun (1 / 2 - γ / 2) F :=
  NOF.PublicCoin.distributionalComplexity_le_ecomplexity fun _ _ => trivial

/-- **Theorem 3.2** (discrepancy lower bound for distributional complexity, `paper.md:140-143`):
`log₂(γ / disc_μ(F)) ≤ D_{1/2 - γ/2, μ}(F)`. -/
theorem theorem_3_2 (F : (∀ i, X i) → Bool) (μ : PMF (∀ i, X i)) {γ : ℝ} (hγ : 0 < γ)
    (hdisc : 0 < NOF.discrepancy μ F) {c : ℕ}
    (hc : NOF.Protocol.distributionalComplexity (1 / 2 - γ / 2) (fun x b => F x = b) μ ≤ c) :
    Real.logb 2 (γ / NOF.discrepancy μ F) ≤ (c : ℝ) := by
  obtain ⟨p, herr, hdepth⟩ := NOF.Protocol.distributionalComplexity_le_iff.mp hc
  have h1 := p.two_mul_le_two_pow_mul_discrepancy (γ := γ / 2) herr
  have h2 : γ ≤ (2 : ℝ) ^ c * NOF.discrepancy μ F := by
    have hpow : (2 : ℝ) ^ p.depth ≤ (2 : ℝ) ^ c :=
      pow_le_pow_right₀ one_le_two hdepth
    have hD0 : 0 ≤ NOF.discrepancy μ F := NOF.discrepancy_nonneg
    have hmul := mul_le_mul_of_nonneg_right hpow hD0
    linarith
  have hdiv : γ / NOF.discrepancy μ F ≤ (2 : ℝ) ^ c := (div_le_iff₀ hdisc).mpr h2
  calc Real.logb 2 (γ / NOF.discrepancy μ F)
      ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
        Real.logb_le_logb_of_le one_lt_two (div_pos hγ hdisc) hdiv
    _ = (c : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

end DiscrepancyMethod

/-! ### Theorem 4.3, Theorem 3.4, and Theorem 3.3: Generalized discrepancy method -/

section GeneralizedDiscrepancy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- **Theorem 4.3** (Variable-error generalized discrepancy; `paper.md:350-354`): if a public-coin
NOF protocol `μ` of depth at most `c` errs on each input `x` with probability at most `E x`, then
for every Boolean function `H` and distribution `P`,
`⟨F, H ∘ P⟩ - 2 ⟨P, E⟩ ≤ 2 ^ c * disc_P(H)`. -/
theorem theorem_4_3 (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i)) (E : (∀ i, X i) → ℝ)
    {μ : NOF.PublicCoin X Bool} {c : ℕ} (hc : μ.depth ≤ c)
    (hE : ∀ x, μ.errorProb (fun x b => F x = b) x ≤ E x) :
    innerProd (fun x => signVal (F x)) (hadamard (fun x => signVal (H x)) (pmfReal P)) -
        2 * innerProd (pmfReal P) E ≤
      (2 : ℝ) ^ c * NOF.discrepancy P H := by
  classical
  -- Step 1: Bound `⟨F - E_p[p.run], H ∘ P⟩ ≤ 2 ⟨P, E⟩` pointwise in `x`.
  have hpt (x : ∀ i, X i) :
      signVal (F x) * (signVal (H x) * (P x).toReal) -
          2 * ((P x).toReal * E x) ≤
        (P x).toReal * signVal (H x) *
          (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x)) := by
    have hdiff : signVal (F x) -
          (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x)) =
        ∑' p : NOF.Protocol X Bool, (μ p).toReal * (signVal (F x) - signVal (p.run x)) := by
      have h1 : Summable fun p : NOF.Protocol X Bool => (μ p).toReal * signVal (F x) :=
        summable_pmf_mul_of_bdd μ (B := 1) fun _ => by rw [abs_signVal]
      have h2 : Summable fun p : NOF.Protocol X Bool => (μ p).toReal * signVal (p.run x) :=
        summable_pmf_mul_of_bdd μ (B := 1) fun _ => by rw [abs_signVal]
      have h3 : signVal (F x) = ∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (F x) := by
        rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]
      conv_lhs => rw [h3]
      rw [← h1.tsum_sub h2]
      exact tsum_congr fun p => by ring
    have herr_tsum : μ.errorProb (fun x b => F x = b) x =
        ∑' p : NOF.Protocol X Bool,
          (μ p).toReal * if ¬(F x = p.run x) then (1 : ℝ) else 0 := by
      simpa [NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb] using
        toOuterMeasure_toReal_eq_tsum_ite μ {p : NOF.Protocol X Bool | ¬(F x = p.run x)}
    have habs : |signVal (F x) -
          (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x))| ≤
        2 * E x := by
      rw [hdiff]
      have hsum_abs : Summable fun p : NOF.Protocol X Bool =>
          |(μ p).toReal * (signVal (F x) - signVal (p.run x))| := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
          ((Cslib.Probability.PMF.summable_toReal μ).mul_right 2)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        cases F x <;> cases p.run x <;> norm_num [signVal]
      have hsum_err : Summable fun p : NOF.Protocol X Bool =>
          (μ p).toReal * (2 * if ¬(F x = p.run x) then (1 : ℝ) else 0) :=
        summable_pmf_mul_of_bdd μ (B := 2) fun p => by split_ifs <;> norm_num
      calc |∑' p : NOF.Protocol X Bool, (μ p).toReal * (signVal (F x) - signVal (p.run x))|
          ≤ ∑' p : NOF.Protocol X Bool, |(μ p).toReal * (signVal (F x) - signVal (p.run x))| := by
            have hnorm : Summable fun p : NOF.Protocol X Bool =>
                ‖(μ p).toReal * (signVal (F x) - signVal (p.run x))‖ := by
              simpa only [Real.norm_eq_abs] using hsum_abs
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' p : NOF.Protocol X Bool,
            (μ p).toReal * (2 * if ¬(F x = p.run x) then (1 : ℝ) else 0) := by
            refine hsum_abs.tsum_le_tsum (fun p => ?_) hsum_err
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            cases F x <;> cases p.run x <;> norm_num [signVal]
        _ = 2 * μ.errorProb (fun x b => F x = b) x := by
            rw [herr_tsum, ← tsum_mul_left]
            exact tsum_congr fun p => by ring
        _ ≤ 2 * E x := by linarith [hE x]
    have hmul : (signVal (F x) -
          (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x))) *
          signVal (H x) ≤ 2 * E x := by
      have h1 : (signVal (F x) -
          (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x))) *
          signVal (H x) ≤
          |signVal (F x) -
            (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x))| := by
        calc _ ≤ |(signVal (F x) -
              (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x))) *
              signVal (H x)| := le_abs_self _
          _ = |signVal (F x) -
              (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x))| := by
              rw [abs_mul, abs_signVal, mul_one]
      exact h1.trans habs
    have hP0 : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
    nlinarith
  -- Step 2: Sum over `x` and swap the finite sum with `∑' p`, applying the discrepancy bound.
  have hswap : ∑ x : ∀ i, X i, (P x).toReal * signVal (H x) *
        (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x)) =
      ∑' p : NOF.Protocol X Bool, (μ p).toReal *
        (∑ x : ∀ i, X i, (P x).toReal * signVal (H x) * signVal (p.run x)) := by
    have hmul_sum (x : ∀ i, X i) :
        (P x).toReal * signVal (H x) *
            (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x)) =
          ∑' p : NOF.Protocol X Bool,
            (μ p).toReal * ((P x).toReal * signVal (H x) * signVal (p.run x)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by ring
    simp_rw [hmul_sum]
    rw [← Summable.tsum_finsetSum (f := fun x (p : NOF.Protocol X Bool) =>
      (μ p).toReal * ((P x).toReal * signVal (H x) * signVal (p.run x))) (fun x _ =>
        summable_pmf_mul_of_bdd μ (B := (P x).toReal) fun p => by
          rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
            abs_of_nonneg ENNReal.toReal_nonneg])]
    exact tsum_congr fun p => by rw [← Finset.mul_sum]
  have hdisc_bound :
      ∑' p : NOF.Protocol X Bool, (μ p).toReal *
          (∑ x : ∀ i, X i, (P x).toReal * signVal (H x) * signVal (p.run x)) ≤
        (2 : ℝ) ^ c * NOF.discrepancy P H := by
    refine tsum_pmf_mul_le μ ⟨1, fun p => ?_⟩ fun p hp => ?_
    · calc |∑ x, (P x).toReal * signVal (H x) * signVal (p.run x)|
          ≤ ∑ x, |(P x).toReal * signVal (H x) * signVal (p.run x)| := abs_sum_le_sum_abs _ _
        _ = ∑ x, (P x).toReal := sum_congr rfl fun x _ => by
            rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
              abs_of_nonneg ENNReal.toReal_nonneg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal P
    · have hp_depth : p.depth ≤ c := by
        exact_mod_cast (NOF.PublicCoin.depth_le_depth hp).trans hc
      have hcorr := p.abs_sum_mul_signVal_le P H (fun _ _ => true)
      simp only [NOF.cylinderIntersection_true, Set.mem_univ, filter_true] at hcorr
      exact (le_abs_self _).trans <| hcorr.trans <|
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp_depth) NOF.discrepancy_nonneg
  calc innerProd (fun x => signVal (F x)) (hadamard (fun x => signVal (H x)) (pmfReal P)) -
          2 * innerProd (pmfReal P) E
      = ∑ x, (signVal (F x) * (signVal (H x) * (P x).toReal) - 2 * ((P x).toReal * E x)) := by
        simp only [innerProd_eq_sum, hadamard_apply, pmfReal_apply, Finset.mul_sum,
          Finset.sum_sub_distrib]
    _ ≤ ∑ x, (P x).toReal * signVal (H x) *
          (∑' p : NOF.Protocol X Bool, (μ p).toReal * signVal (p.run x)) :=
        sum_le_sum fun x _ => hpt x
    _ = ∑' p : NOF.Protocol X Bool, (μ p).toReal *
          (∑ x, (P x).toReal * signVal (H x) * signVal (p.run x)) := hswap
    _ ≤ (2 : ℝ) ^ c * NOF.discrepancy P H := hdisc_bound

/-- Division form of Theorem 4.3 when `disc_P(H) > 0`. -/
theorem theorem_4_3_div (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i)) (E : (∀ i, X i) → ℝ)
    {μ : NOF.PublicCoin X Bool} {c : ℕ} (hc : μ.depth ≤ c)
    (hE : ∀ x, μ.errorProb (fun x b => F x = b) x ≤ E x)
    (hdisc : 0 < NOF.discrepancy P H) :
    (innerProd (fun x => signVal (F x)) (hadamard (fun x => signVal (H x)) (pmfReal P)) -
        2 * innerProd (pmfReal P) E) / NOF.discrepancy P H ≤
      (2 : ℝ) ^ c :=
  (div_le_iff₀ hdisc).mpr (theorem_4_3 F H P E hc hE)

/-- **Theorem 3.4** (Multiparty generalized discrepancy method; `paper.md:179-183`):
for any `F, H : (∀ i, X i) → Bool`, distribution `P`, and `ε ∈ [0, 1/2)`, any public-coin
protocol of cost `c` with error at most `ε` satisfies
`⟨F, H ∘ P⟩ - 2 ε ≤ 2 ^ c * disc_P(H)`. -/
theorem theorem_3_4_mul (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i)) {ε : ℝ} {c : ℕ}
    (hc : NOF.PublicCoin.ecomplexityFun ε F ≤ c) :
    innerProd (fun x => signVal (F x)) (hadamard (fun x => signVal (H x)) (pmfReal P)) - 2 * ε ≤
      (2 : ℝ) ^ c * NOF.discrepancy P H := by
  obtain ⟨μ, hμ, hdepth⟩ := NOF.PublicCoin.ecomplexity_le_iff.mp hc
  have h43 := theorem_4_3 F H P (fun _ => ε) hdepth (fun x => hμ x trivial)
  have hE : innerProd (pmfReal P) (fun _ => ε) = ε := by
    simp only [innerProd_eq_sum, pmfReal_apply, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
      one_mul]
  rwa [hE] at h43

/-- Logarithmic form of **Theorem 3.4** (`paper.md:179-183`). -/
theorem theorem_3_4 (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i)) {ε : ℝ} {c : ℕ}
    (hc : NOF.PublicCoin.ecomplexityFun ε F ≤ c)
    (hnum : 0 < innerProd (fun x => signVal (F x)) (hadamard (fun x => signVal (H x)) (pmfReal P)) -
      2 * ε)
    (hdisc : 0 < NOF.discrepancy P H) :
    Real.logb 2 ((innerProd (fun x => signVal (F x))
        (hadamard (fun x => signVal (H x)) (pmfReal P)) - 2 * ε) / NOF.discrepancy P H) ≤
      (c : ℝ) := by
  have h := theorem_3_4_mul F H P hc
  have hdiv : (innerProd (fun x => signVal (F x))
      (hadamard (fun x => signVal (H x)) (pmfReal P)) - 2 * ε) / NOF.discrepancy P H ≤
      (2 : ℝ) ^ c := (div_le_iff₀ hdisc).mpr h
  calc Real.logb 2 _
      ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
        Real.logb_le_logb_of_le one_lt_two (div_pos hnum hdisc) hdiv
    _ = (c : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **Theorem 3.3** (Two-party generalized discrepancy method; `paper.md:151-155`):
for any two-party functions `F, H : X → Y → Bool`, distribution `P` on `X × Y`, and `ε`,
`⟨F, H ∘ P⟩ - 2 ε ≤ 2 ^ c * disc_P(H)` whenever `R_ε(F) ≤ c`. -/
theorem theorem_3_3_mul {A B : Type*} [Fintype A] [Fintype B]
    (F H : A → B → Bool) (P : PMF (A × B)) {ε : ℝ} {c : ℕ}
    (hc : Communication.PublicCoin.ecomplexityFun ε F ≤ c) :
    innerProd (fun q : A × B => signVal (F q.1 q.2))
        (hadamard (fun q : A × B => signVal (H q.1 q.2)) (pmfReal P)) - 2 * ε ≤
      (2 : ℝ) ^ c * Communication.discrepancy P H := by
  classical
  obtain ⟨μ, hμ, hdepth⟩ := Communication.PublicCoin.ecomplexity_le_iff.mp hc
  have hpt (q : A × B) :
      signVal (F q.1 q.2) * (signVal (H q.1 q.2) * (P q).toReal) - 2 * ((P q).toReal * ε) ≤
        (P q).toReal * signVal (H q.1 q.2) *
          (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2)) := by
    have hdiff : signVal (F q.1 q.2) -
          (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2)) =
        ∑' p : Communication.Protocol A B Bool,
          (μ p).toReal * (signVal (F q.1 q.2) - signVal (p.run q.1 q.2)) := by
      have h1 : Summable fun p : Communication.Protocol A B Bool =>
          (μ p).toReal * signVal (F q.1 q.2) :=
        summable_pmf_mul_of_bdd μ (B := 1) fun _ => by rw [abs_signVal]
      have h2 : Summable fun p : Communication.Protocol A B Bool =>
          (μ p).toReal * signVal (p.run q.1 q.2) :=
        summable_pmf_mul_of_bdd μ (B := 1) fun _ => by rw [abs_signVal]
      have h3 : signVal (F q.1 q.2) =
          ∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (F q.1 q.2) := by
        rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]
      conv_lhs => rw [h3]
      rw [← h1.tsum_sub h2]
      exact tsum_congr fun p => by ring
    have herr_tsum : μ.errorProb (fun a b out => F a b = out) q.1 q.2 =
        ∑' p : Communication.Protocol A B Bool,
          (μ p).toReal * if ¬(F q.1 q.2 = p.run q.1 q.2) then (1 : ℝ) else 0 := by
      simpa [Communication.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb] using
        toOuterMeasure_toReal_eq_tsum_ite μ
          {p : Communication.Protocol A B Bool | ¬(F q.1 q.2 = p.run q.1 q.2)}
    have habs : |signVal (F q.1 q.2) -
          (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2))| ≤
        2 * ε := by
      rw [hdiff]
      have hsum_abs : Summable fun p : Communication.Protocol A B Bool =>
          |(μ p).toReal * (signVal (F q.1 q.2) - signVal (p.run q.1 q.2))| := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
          ((Cslib.Probability.PMF.summable_toReal μ).mul_right 2)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        cases F q.1 q.2 <;> cases p.run q.1 q.2 <;> norm_num [signVal]
      have hsum_err : Summable fun p : Communication.Protocol A B Bool =>
          (μ p).toReal * (2 * if ¬(F q.1 q.2 = p.run q.1 q.2) then (1 : ℝ) else 0) :=
        summable_pmf_mul_of_bdd μ (B := 2) fun p => by split_ifs <;> norm_num
      calc |∑' p, (μ p).toReal * (signVal (F q.1 q.2) - signVal (p.run q.1 q.2))|
          ≤ ∑' p, |(μ p).toReal * (signVal (F q.1 q.2) - signVal (p.run q.1 q.2))| := by
            have hnorm : Summable fun p : Communication.Protocol A B Bool =>
                ‖(μ p).toReal * (signVal (F q.1 q.2) - signVal (p.run q.1 q.2))‖ := by
              simpa only [Real.norm_eq_abs] using hsum_abs
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' p, (μ p).toReal * (2 * if ¬(F q.1 q.2 = p.run q.1 q.2) then (1 : ℝ) else 0) := by
            refine hsum_abs.tsum_le_tsum (fun p => ?_) hsum_err
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            cases F q.1 q.2 <;> cases p.run q.1 q.2 <;> norm_num [signVal]
        _ = 2 * μ.errorProb (fun a b out => F a b = out) q.1 q.2 := by
            rw [herr_tsum, ← tsum_mul_left]
            exact tsum_congr fun p => by ring
        _ ≤ 2 * ε := by linarith [hμ q.1 trivial q.2 trivial]
    have hmul : (signVal (F q.1 q.2) -
          (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2))) *
          signVal (H q.1 q.2) ≤ 2 * ε :=
      ((le_abs_self _).trans_eq (by rw [abs_mul, abs_signVal, mul_one])).trans habs
    have hP0 : 0 ≤ (P q).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hswap : ∑ q : A × B, (P q).toReal * signVal (H q.1 q.2) *
        (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2)) =
      ∑' p : Communication.Protocol A B Bool, (μ p).toReal *
        (∑ q : A × B, (P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2)) := by
    have hmul_sum (q : A × B) :
        (P q).toReal * signVal (H q.1 q.2) *
            (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2)) =
          ∑' p : Communication.Protocol A B Bool,
            (μ p).toReal * ((P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by ring
    simp_rw [hmul_sum]
    rw [← Summable.tsum_finsetSum (f := fun q (p : Communication.Protocol A B Bool) =>
      (μ p).toReal * ((P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2))) (fun q _ =>
        summable_pmf_mul_of_bdd μ (B := (P q).toReal) fun p => by
          rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
            abs_of_nonneg ENNReal.toReal_nonneg])]
    exact tsum_congr fun p => by rw [← Finset.mul_sum]
  have hdisc_bound :
      ∑' p : Communication.Protocol A B Bool, (μ p).toReal *
          (∑ q : A × B, (P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2)) ≤
        (2 : ℝ) ^ c * Communication.discrepancy P H := by
    refine tsum_pmf_mul_le μ ⟨1, fun p => ?_⟩ fun p hp => ?_
    · calc |∑ q : A × B, (P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2)|
          ≤ ∑ q : A × B, |(P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2)| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ q : A × B, (P q).toReal := sum_congr rfl fun q _ => by
            rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
              abs_of_nonneg ENNReal.toReal_nonneg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal P
    · have hp_depth : p.depth ≤ c := by
        exact_mod_cast (Communication.PublicCoin.depth_le_depth hp).trans hdepth
      have hcorr := p.abs_sum_mul_signVal_le P H
      rw [← Fintype.sum_prod_type'] at hcorr
      have hleaves : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ c :=
        (Nat.cast_le.mpr p.leafCount_le_two_pow_depth).trans
          (by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp_depth))
      exact (le_abs_self _).trans <| hcorr.trans <|
        mul_le_mul_of_nonneg_right hleaves Communication.discrepancy_nonneg
  calc innerProd (fun q : A × B => signVal (F q.1 q.2))
          (hadamard (fun q : A × B => signVal (H q.1 q.2)) (pmfReal P)) - 2 * ε
      = ∑ q : A × B, (signVal (F q.1 q.2) * (signVal (H q.1 q.2) * (P q).toReal) -
          2 * ((P q).toReal * ε)) := by
        have hPsum : 2 * ε = ∑ q : A × B, 2 * ((P q).toReal * ε) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [hPsum, innerProd_eq_sum, ← Finset.sum_sub_distrib]
        rfl
    _ ≤ ∑ q : A × B, (P q).toReal * signVal (H q.1 q.2) *
          (∑' p : Communication.Protocol A B Bool, (μ p).toReal * signVal (p.run q.1 q.2)) :=
        sum_le_sum fun q _ => hpt q
    _ = ∑' p : Communication.Protocol A B Bool, (μ p).toReal *
          (∑ q : A × B, (P q).toReal * signVal (H q.1 q.2) * signVal (p.run q.1 q.2)) := hswap
    _ ≤ (2 : ℝ) ^ c * Communication.discrepancy P H := hdisc_bound

/-- Logarithmic form of **Theorem 3.3** (`paper.md:151-155`). -/
theorem theorem_3_3 {A B : Type*} [Fintype A] [Fintype B]
    (F H : A → B → Bool) (P : PMF (A × B)) {ε : ℝ} {c : ℕ}
    (hc : Communication.PublicCoin.ecomplexityFun ε F ≤ c)
    (hnum : 0 < innerProd (fun q : A × B => signVal (F q.1 q.2))
        (hadamard (fun q : A × B => signVal (H q.1 q.2)) (pmfReal P)) - 2 * ε)
    (hdisc : 0 < Communication.discrepancy P H) :
    Real.logb 2 ((innerProd (fun q : A × B => signVal (F q.1 q.2))
        (hadamard (fun q : A × B => signVal (H q.1 q.2)) (pmfReal P)) - 2 * ε) /
        Communication.discrepancy P H) ≤ (c : ℝ) := by
  have h := theorem_3_3_mul F H P hc
  have hdiv : (innerProd (fun q : A × B => signVal (F q.1 q.2))
      (hadamard (fun q : A × B => signVal (H q.1 q.2)) (pmfReal P)) - 2 * ε) /
      Communication.discrepancy P H ≤ (2 : ℝ) ^ c := (div_le_iff₀ hdisc).mpr h
  calc Real.logb 2 _
      ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
        Real.logb_le_logb_of_le one_lt_two (div_pos hnum hdisc) hdiv
    _ = (c : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

end GeneralizedDiscrepancy

/-! ### Theorem 4.1 and Corollary 4.2: New criteria for `N(F)` and `MA(F)` -/

section NewCriteria

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Probability mass of `{x | F x = bF ∧ H x = bH}` under `P`. -/
noncomputable def jointProb (P : PMF (∀ i, X i)) (F H : (∀ i, X i) → Bool)
    (bF bH : Bool) : ℝ :=
  (P.toOuterMeasure {x | F x = bF ∧ H x = bH}).toReal

/-- Sum formula for `jointProb` over a finite domain. -/
theorem jointProb_eq_sum (P : PMF (∀ i, X i)) (F H : (∀ i, X i) → Bool) (bF bH : Bool) :
    jointProb P F H bF bH = ∑ x with F x = bF ∧ H x = bH, (P x).toReal := by
  rw [jointProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  simp

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- Nonnegativity of `jointProb`. -/
theorem jointProb_nonneg (P : PMF (∀ i, X i)) (F H : (∀ i, X i) → Bool) (bF bH : Bool) :
    0 ≤ jointProb P F H bF bH :=
  ENNReal.toReal_nonneg

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- Upper bound `jointProb ≤ 1`. -/
theorem jointProb_le_one (P : PMF (∀ i, X i)) (F H : (∀ i, X i) → Bool) (bF bH : Bool) :
    jointProb P F H bF bH ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one P _

/-- Signed correlation of the `true`-indicator of a deterministic NOF protocol with `-H ∘ P` on a
cylinder intersection is bounded by `2 ^ depth * disc_P(H)`. -/
theorem abs_sum_indicator_run_true_le (p : NOF.Protocol X Bool) (P : PMF (∀ i, X i))
    (H : (∀ i, X i) → Bool) (φ : ∀ i, NOF.View X i → Bool) :
    |∑ x with x ∈ NOF.cylinderIntersection φ,
        (if p.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal| ≤
      (2 : ℝ) ^ p.depth * NOF.discrepancy P H := by
  induction p generalizing φ with
  | output z =>
    cases z
    · simp [NOF.discrepancy_nonneg]
    · simp only [NOF.Protocol.run_output, ite_true, one_mul, NOF.Protocol.depth_output, pow_zero]
      have heq : ∑ x with x ∈ NOF.cylinderIntersection φ, -signVal (H x) * (P x).toReal =
          -(∑ x with x ∈ NOF.cylinderIntersection φ, (P x).toReal * signVal (H x)) := by
        rw [← Finset.sum_neg_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [heq, abs_neg]
      exact NOF.abs_sum_le_discrepancy P H φ
  | speak i send p₀ p₁ ih₀ ih₁ =>
    let ψ (b : Bool) : ∀ j, NOF.View X j → Bool :=
      Function.update φ i fun v => φ i v && (send v == b)
    have hψ (b : Bool) (x : ∀ j, X j) :
        x ∈ NOF.cylinderIntersection (ψ b) ↔
          x ∈ NOF.cylinderIntersection φ ∧ send (NOF.view i x) = b := by
      simp only [NOF.mem_cylinderIntersection, ψ,
        Function.forall_update_iff φ
          (p := fun j (g : NOF.View X j → Bool) => g (NOF.view j x) = true),
        Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨⟨hi, hb⟩, hne⟩ => ⟨fun j => if hj : j = i then hj ▸ hi else hne j hj, hb⟩,
        fun ⟨h, hb⟩ => ⟨⟨h i, hb⟩, fun j _ => h j⟩⟩
    have hsplit : ∑ x with x ∈ NOF.cylinderIntersection φ,
          (if (NOF.Protocol.speak i send p₀ p₁).run x = true then (1 : ℝ) else 0) *
            (-signVal (H x)) * (P x).toReal =
        (∑ x with x ∈ NOF.cylinderIntersection (ψ false),
            (if p₀.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal) +
          (∑ x with x ∈ NOF.cylinderIntersection (ψ true),
            (if p₁.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal) := by
      simp only [sum_filter, hψ, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ NOF.cylinderIntersection φ <;>
        cases hs : send (NOF.view i x) <;> simp [hx, hs]
    rw [hsplit]
    have hD : 0 ≤ NOF.discrepancy P H := NOF.discrepancy_nonneg
    have h₀ : (2 : ℝ) ^ p₀.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ one_le_two (le_max_left _ _)
    have h₁ : (2 : ℝ) ^ p₁.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ one_le_two (le_max_right _ _)
    calc _ ≤ |∑ x with x ∈ NOF.cylinderIntersection (ψ false),
            (if p₀.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal| +
          |∑ x with x ∈ NOF.cylinderIntersection (ψ true),
            (if p₁.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal| :=
          abs_add_le _ _
      _ ≤ (2 : ℝ) ^ p₀.depth * NOF.discrepancy P H +
            (2 : ℝ) ^ p₁.depth * NOF.discrepancy P H := add_le_add (ih₀ (ψ false)) (ih₁ (ψ true))
      _ ≤ (2 : ℝ) ^ max p₀.depth p₁.depth * NOF.discrepancy P H +
            (2 : ℝ) ^ max p₀.depth p₁.depth * NOF.discrepancy P H := by gcongr
      _ = (2 : ℝ) ^ (NOF.Protocol.speak i send p₀ p₁).depth * NOF.discrepancy P H := by
          rw [NOF.Protocol.depth_speak, pow_succ]; ring

/-- Multiplicative form of **Theorem 4.1 (4.1)** (`paper.md:272-288`):
if `N(F) ≤ c`, then `α ≤ 2 ^ c * (β + disc_P(H))`, where `α = P(F⁻¹(-1) ∩ H⁻¹(-1))` and
`β = P(F⁻¹(-1) ∩ H⁻¹(+1))`. -/
theorem theorem_4_1_nondet_mul (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i)) {c : ℕ}
    (hc : nondetComplexity F ≤ c) :
    jointProb P F H true true ≤
      (2 : ℝ) ^ c * (jointProb P F H true false + NOF.discrepancy P H) := by
  obtain ⟨Q, hQ, hcost⟩ := nondetComplexity_le_iff.mp hc
  set S : (∀ i, X i) → ℝ := fun x =>
    ∑ w : BitString Q.guessBits, if (Q.proto w).run x = true then (1 : ℝ) else 0
  have hS_nonneg (x : ∀ i, X i) : 0 ≤ S x :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hS_le (x : ∀ i, X i) : S x ≤ (2 : ℝ) ^ c := by
    calc S x ≤ ∑ _w : BitString Q.guessBits, (1 : ℝ) :=
          sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (2 : ℝ) ^ Q.guessBits := by simp
      _ ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ one_le_two (le_trans (Nat.le_add_right _ _) hcost)
  have hS_true (x : ∀ i, X i) (hx : F x = true) : 1 ≤ S x := by
    obtain ⟨w, hw⟩ := hQ.1 x hx
    calc (1 : ℝ) = (if (Q.proto w).run x = true then (1 : ℝ) else 0) := by simp [hw]
      _ ≤ S x := single_le_sum (f := fun w => if (Q.proto w).run x = true then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_univ w)
  have hS_false (x : ∀ i, X i) (hx : F x = false) : S x = 0 :=
    sum_eq_zero fun w _ => by simp [hQ.2 x hx w]
  -- Lower bound: `∑ x, S x * (-signVal (H x)) * P(x) ≥ α - 2^c * β`.
  have hlower : jointProb P F H true true - (2 : ℝ) ^ c * jointProb P F H true false ≤
      ∑ x, S x * (-signVal (H x)) * (P x).toReal := by
    rw [jointProb_eq_sum, jointProb_eq_sum, Finset.mul_sum, sum_filter, sum_filter,
      ← Finset.sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have hP0 : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
    cases hFx : F x <;> cases hHx : H x
    · simp [hS_false x hFx]
    · simp [hS_false x hFx]
    · simp [signVal_false]
      nlinarith [hS_le x]
    · simp [signVal_true]
      nlinarith [hS_true x hFx]
  -- Upper bound: `∑ x, S x * (-signVal (H x)) * P(x) ≤ 2^c * disc_P(H)`.
  have hupper : ∑ x, S x * (-signVal (H x)) * (P x).toReal ≤
      (2 : ℝ) ^ c * NOF.discrepancy P H := by
    have hswap : ∑ x, S x * (-signVal (H x)) * (P x).toReal =
        ∑ w : BitString Q.guessBits, ∑ x,
          (if (Q.proto w).run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal := by
      simp only [S, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap]
    calc _ ≤ ∑ _w : BitString Q.guessBits, (2 : ℝ) ^ Q.commBits * NOF.discrepancy P H := by
          refine sum_le_sum fun w _ => ?_
          have h := abs_sum_indicator_run_true_le (Q.proto w) P H (fun _ _ => true)
          simp only [NOF.cylinderIntersection_true, Set.mem_univ, filter_true] at h
          exact (le_abs_self _).trans <| h.trans <|
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Q.depth_le w))
              NOF.discrepancy_nonneg
      _ = (2 : ℝ) ^ (Q.guessBits + Q.commBits) * NOF.discrepancy P H := by
          rw [sum_const, card_univ, card_bitString, nsmul_eq_mul, ← mul_assoc]
          push_cast
          rw [← pow_add]
      _ ≤ (2 : ℝ) ^ c * NOF.discrepancy P H :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hcost) NOF.discrepancy_nonneg
  linarith

/-- **Theorem 4.1 (4.1)** (`paper.md:272-288`): `N(F) ≥ log₂(α / (β + disc_P(H)))`. -/
theorem theorem_4_1_nondet (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i))
    (hα : 0 < jointProb P F H true true)
    (hden : 0 < jointProb P F H true false + NOF.discrepancy P H) {c : ℕ}
    (hc : nondetComplexity F ≤ c) :
    Real.logb 2 (jointProb P F H true true /
        (jointProb P F H true false + NOF.discrepancy P H)) ≤ (c : ℝ) := by
  have hmul := theorem_4_1_nondet_mul F H P hc
  have hdiv : jointProb P F H true true /
      (jointProb P F H true false + NOF.discrepancy P H) ≤ (2 : ℝ) ^ c :=
    (div_le_iff₀ hden).mpr hmul
  calc Real.logb 2 _
      ≤ Real.logb 2 ((2 : ℝ) ^ c) :=
        Real.logb_le_logb_of_le one_lt_two (div_pos hα hden) hdiv
    _ = (c : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Key arithmetic step for Theorem 4.1 (4.2): from `1 ≤ c`, `1 ≤ L`, and
`Q ≤ 14 * c^2 + 24 * c * L`, we obtain `min (√Q / 7) (Q / (38 * L)) ≤ c`. -/
private theorem min_sqrt_div_le_of_quadratic {c Q L : ℝ} (hc0 : 0 ≤ c) (hL : 0 < L)
    (hQ : Q ≤ 14 * c ^ 2 + 24 * c * L) :
    min (Real.sqrt Q / 7) (Q / (38 * L)) ≤ c := by
  by_cases h1 : c ≤ L
  · have h38 : Q ≤ 38 * c * L := by nlinarith
    exact (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · push Not at h1
    have h38 : Q ≤ 38 * c ^ 2 := by nlinarith
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7)]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- If `F` has a cost-0 Merlin–Arthur protocol with error `1/3` and takes the value `true` on
some input, then `F` is constantly `true`. -/
private theorem eq_true_of_ma_cost_zero {F : (∀ i, X i) → Bool} {M : MAProtocol X}
    (hM : M.Solves (1 / 3) F) (h0 : M.cost = 0) {x₀ : ∀ i, X i} (hx₀ : F x₀ = true)
    (x : ∀ i, X i) : F x = true := by
  have hc0 : M.commBits = 0 := by rw [MAProtocol.cost_eq_add] at h0; omega
  obtain ⟨w, hw⟩ := hM.1 x₀ hx₀
  have hrun_const (p : NOF.Protocol X Bool) (hp : p ∈ (M.proto w).support) :
      p.run x = p.run x₀ := by
    have hd : p.depth = 0 := by
      have hle := (NOF.PublicCoin.depth_le_depth hp).trans (M.depth_le w)
      rw [hc0] at hle
      exact Nat.le_zero.mp (by exact_mod_cast hle)
    cases p with
    | output z => rfl
    | speak _ _ _ _ => simp at hd
  by_contra hne
  have hFx : F x = false := Bool.eq_false_iff.mpr hne
  have hx := hM.2 x hFx w
  have herr_sum : (M.proto w).errorProb (fun _ b => b = true) x₀ +
      (M.proto w).errorProb (fun _ b => b = false) x = 1 := by
    simp only [NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb]
    have hsame : ((M.proto w).toOuterMeasure {p | ¬p.run x = false}).toReal =
        ((M.proto w).toOuterMeasure {p | p.run x₀ = true}).toReal := by
      rw [toOuterMeasure_toReal_eq_tsum_ite, toOuterMeasure_toReal_eq_tsum_ite]
      refine tsum_congr fun p => ?_
      by_cases hp : p ∈ (M.proto w).support
      · simp only [Set.mem_ofPred_eq, hrun_const p hp]
        congr 1
        split_ifs with h1 h2 <;> simp_all
      · simp [(PMF.apply_eq_zero_iff (M.proto w) p).mpr hp]
    rw [hsame, add_comm]
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (M.proto w)
      {p : NOF.Protocol X Bool | p.run x₀ = true}
    simpa [Set.compl_ofPred] using hcompl
  linarith

/-- **Theorem 4.1 (4.2)** (`paper.md:272-296`): with `α = P(F⁻¹(-1) ∩ H⁻¹(-1))`,
`β = P(F⁻¹(-1) ∩ H⁻¹(+1))`, and `Q = log₂(α / (β + disc_P(H)))`, every `(1/3)`-error
Merlin–Arthur protocol for `F` of cost `c` satisfies
`min (√Q / 7) (Q / (38 * log₂(2 / α))) ≤ c`. -/
theorem theorem_4_1_ma (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i))
    (hα : 0 < jointProb P F H true true)
    (hden : 0 < jointProb P F H true false + NOF.discrepancy P H) {c : ℕ}
    (hc : maComplexityStd F ≤ c) :
    let α := jointProb P F H true true
    let β := jointProb P F H true false
    let Q := Real.logb 2 (α / (β + NOF.discrepancy P H))
    min (Real.sqrt Q / 7) (Q / (38 * Real.logb 2 (2 / α))) ≤ (c : ℝ) := by
  classical
  set α := jointProb P F H true true
  set β := jointProb P F H true false
  set D := NOF.discrepancy P H
  set Q := Real.logb 2 (α / (β + D))
  have hα_le : α ≤ 1 := jointProb_le_one P F H true true
  have h2α : (2 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα]; linarith
  have hL_ge_one : 1 ≤ Real.logb 2 (2 / α) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (2 / α) := Real.logb_le_logb_of_le one_lt_two (by norm_num) h2α
  have hL_pos : 0 < Real.logb 2 (2 / α) := by linarith
  -- If `Q ≤ 0`, the bound holds trivially since `c ≥ 0`.
  by_cases hQpos : Q ≤ 0
  · refine (min_le_right _ _).trans ?_
    exact (div_nonpos_of_nonpos_of_nonneg hQpos (by positivity)).trans (Nat.cast_nonneg c)
  push Not at hQpos
  obtain ⟨M, hM, hcost⟩ := maComplexity_le_iff.mp hc
  -- Step 1: Since `Q > 0`, `M.cost ≥ 1` (hence `c ≥ 1`).
  have hMc_pos : 1 ≤ M.cost := by
    by_contra hzero
    have hM0 : M.cost = 0 := by omega
    have hex : ∃ x₀, F x₀ = true := by
      have hpos_event : 0 < (P.toOuterMeasure {x | F x = true ∧ H x = true}).toReal := hα
      obtain ⟨x₀, hx₀, -⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff P _).mp hpos_event
      exact ⟨x₀, hx₀.1⟩
    obtain ⟨x₀, hx₀⟩ := hex
    have hFtrue : ∀ x, F x = true := eq_true_of_ma_cost_zero hM hM0 hx₀
    have hdisc_ge : α - β ≤ D := by
      have hall := NOF.abs_sum_le_discrepancy P H (fun _ _ => true)
      simp only [NOF.cylinderIntersection_true, Set.mem_univ, filter_true] at hall
      have hsum : ∑ x, (P x).toReal * signVal (H x) = β - α := by
        dsimp only [α, β]
        rw [jointProb_eq_sum, jointProb_eq_sum, sum_filter, sum_filter, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        cases H x <;> simp [hFtrue x, signVal]
      rw [hsum, abs_sub_comm] at hall
      exact (le_abs_self _).trans hall
    have hQle : Q ≤ 0 := by
      refine Real.logb_nonpos one_lt_two (div_nonneg hα.le hden.le) ?_
      rw [div_le_one hden]; linarith
    linarith
  have hc1 : 1 ≤ c := hMc_pos.trans hcost
  -- Step 2: Amplify each branch `M.proto w` from error `1/3` to `δ = α / 2^(c+1)`.
  set δ : ℝ := α / (2 : ℝ) ^ (c + 1)
  have hδ_pos : 0 < δ := by positivity
  have h1δ_eq : 1 / δ = (2 : ℝ) ^ c * (2 / α) := by
    simp only [δ]
    rw [pow_succ]
    field_simp
  have hlog_inv_δ : Real.logb 2 (1 / δ) = (c : ℝ) + Real.logb 2 (2 / α) := by
    rw [h1δ_eq, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  set k : ℕ := Nat.ceil (Real.logb 2 (1 / δ))
  have hk_ge : Real.logb 2 (1 / δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < Real.logb 2 (1 / δ) + 1 := Nat.ceil_lt_add_one (by linarith)
  set r : ℕ := 6 * k
  have h89_le : (8 / 9 : ℝ) ^ r ≤ δ := by
    have h6 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
    have hpow : (8 / 9 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ k := by
      rw [show r = 6 * k from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h6 k
    have hhalf : (1 / 2 : ℝ) ^ k ≤ δ := by
      have h2k : 1 / δ ≤ (2 : ℝ) ^ k := by
        calc 1 / δ = (2 : ℝ) ^ (Real.logb 2 (1 / δ)) :=
              (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
          _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hk_ge
          _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
      rw [one_div_pow, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hδ_pos]
      exact h2k
    exact hpow.trans hhalf
  -- Step 3: Define the amplified branch protocols `F_w` and their acceptance sum `S(x)`.
  let Fw (w : BitString M.guessBits) : NOF.PublicCoin X Bool := (M.proto w).amplify r
  let ew (w : BitString M.guessBits) (x : ∀ i, X i) : ℝ :=
    ∑' p : NOF.Protocol X Bool, (Fw w p).toReal * if p.run x = true then (1 : ℝ) else 0
  have hew_nonneg (w : BitString M.guessBits) (x : ∀ i, X i) : 0 ≤ ew w x :=
    tsum_nonneg fun p => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have hew_le_one (w : BitString M.guessBits) (x : ∀ i, X i) : ew w x ≤ 1 :=
    tsum_pmf_mul_le (Fw w) ⟨1, fun _ => by split_ifs <;> norm_num⟩ fun _ _ => by
      split_ifs <;> norm_num
  have hew_eq_one_sub (w : BitString M.guessBits) (x : ∀ i, X i) :
      ew w x = 1 - (Fw w).errorProb (fun _ b => true = b) x := by
    have hcomp : (Fw w).errorProb (fun _ b => true = b) x =
        ∑' p : NOF.Protocol X Bool, (Fw w p).toReal * if ¬(true = p.run x) then (1 : ℝ) else 0 := by
      simpa [NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb] using
        toOuterMeasure_toReal_eq_tsum_ite (Fw w) {p : NOF.Protocol X Bool | ¬(true = p.run x)}
    rw [hcomp]
    have h1 := summable_pmf_mul_of_bdd (Fw w) (f := fun p => if p.run x = true then (1 : ℝ) else 0)
      (B := 1) fun _ => by split_ifs <;> norm_num
    have h2 := summable_pmf_mul_of_bdd (Fw w) (f :=
      fun p => if ¬(true = p.run x) then (1 : ℝ) else 0)
      (B := 1) fun _ => by split_ifs <;> norm_num
    have hadd :
        ew w x + ∑' p, (Fw w p).toReal * (if ¬(true = p.run x) then (1 : ℝ) else 0) = 1 := by
      rw [← h1.tsum_add h2]
      calc ∑' p, ((Fw w p).toReal * (if p.run x = true then (1 : ℝ) else 0) +
              (Fw w p).toReal * (if ¬(true = p.run x) then (1 : ℝ) else 0))
          = ∑' p, (Fw w p).toReal := tsum_congr fun p => by
              cases p.run x <;> simp
        _ = 1 := Cslib.Probability.PMF.tsum_toReal (Fw w)
    linarith
  have hew_eq_err_false (w : BitString M.guessBits) (x : ∀ i, X i) :
      ew w x = (Fw w).errorProb (fun _ b => false = b) x := by
    simpa [ew, NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb] using
      (toOuterMeasure_toReal_eq_tsum_ite (Fw w) {p : NOF.Protocol X Bool | ¬(false = p.run x)}).symm
  let S (x : ∀ i, X i) : ℝ := ∑ w : BitString M.guessBits, ew w x
  have hS_nonneg (x : ∀ i, X i) : 0 ≤ S x := sum_nonneg fun w _ => hew_nonneg w x
  have hS_le (x : ∀ i, X i) : S x ≤ (2 : ℝ) ^ c := by
    calc S x ≤ ∑ _w : BitString M.guessBits, (1 : ℝ) := sum_le_sum fun w _ => hew_le_one w x
      _ = (2 : ℝ) ^ M.guessBits := by simp
      _ ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ one_le_two (le_trans (Nat.le_add_right _ _) hcost)
  have hS_true (x : ∀ i, X i) (hx : F x = true) : 1 - δ ≤ S x := by
    obtain ⟨w, hw⟩ := hM.1 x hx
    have hsolves : (M.proto w).Solves (1 / 3) (fun _ b => (fun _ => true) x = b) {x} := by
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      have heq : (fun p : NOF.Protocol X Bool => ¬(true = p.run y)) =
          (fun p : NOF.Protocol X Bool => ¬(p.run y = true)) := by
        funext p; exact propext (not_congr eq_comm)
      simpa [NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, heq] using hw
    have hamp := (hsolves.amplify (by norm_num) r) x (Set.mem_singleton x)
    have h4 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r = (8 / 9 : ℝ) ^ r := by norm_num
    rw [h4] at hamp
    have hge : 1 - δ ≤ ew w x := by
      rw [hew_eq_one_sub]
      linarith
    exact hge.trans (single_le_sum (fun w' _ => hew_nonneg w' x) (mem_univ w))
  have hS_false (x : ∀ i, X i) (hx : F x = false) : S x ≤ δ * (2 : ℝ) ^ c := by
    have hbranch (w : BitString M.guessBits) : ew w x ≤ δ := by
      have hw := hM.2 x hx w
      have hsolves : (M.proto w).Solves (1 / 3) (fun _ b => (fun _ => false) x = b) {x} := by
        intro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        have heq : (fun p : NOF.Protocol X Bool => ¬(false = p.run y)) =
            (fun p : NOF.Protocol X Bool => ¬(p.run y = false)) := by
          funext p; exact propext (not_congr eq_comm)
        simpa [NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, heq] using hw
      have hamp := (hsolves.amplify (by norm_num) r) x (Set.mem_singleton x)
      have h4 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r = (8 / 9 : ℝ) ^ r := by norm_num
      rw [h4] at hamp
      rw [hew_eq_err_false]
      exact hamp.trans h89_le
    calc S x ≤ ∑ _w : BitString M.guessBits, δ := sum_le_sum fun w _ => hbranch w
      _ = (2 : ℝ) ^ M.guessBits * δ := by simp
      _ ≤ (2 : ℝ) ^ c * δ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (le_trans (Nat.le_add_right _ _) hcost)) hδ_pos.le
      _ = δ * (2 : ℝ) ^ c := mul_comm _ _
  -- Step 4: Equation (4.3): `⟨S, -H ∘ P⟩ ≥ α/2 - β * 2^c`.
  have h43 : α / 2 - β * (2 : ℝ) ^ c ≤ ∑ x, S x * (-signVal (H x)) * (P x).toReal := by
    have hsplit : α * (1 - δ) - β * (2 : ℝ) ^ c - (1 - α - β) * (δ * (2 : ℝ) ^ c) ≤
        ∑ x, S x * (-signVal (H x)) * (P x).toReal := by
      have hrem : 1 - α - β = ∑ x with F x = false, (P x).toReal := by
        have htot : ∑ x with F x = true, (P x).toReal + ∑ x with F x = false, (P x).toReal = 1 := by
          rw [sum_filter, sum_filter, ← sum_add_distrib, ← Cslib.Probability.PMF.sum_toReal P]
          refine sum_congr rfl fun x _ => ?_
          cases F x <;> simp
        have htrue_split : α + β = ∑ x with F x = true, (P x).toReal := by
          dsimp only [α, β]
          rw [jointProb_eq_sum, jointProb_eq_sum, sum_filter, sum_filter, sum_filter,
            ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          cases F x <;> cases H x <;> simp
        linarith
      rw [hrem]
      dsimp only [α, β]
      rw [jointProb_eq_sum, jointProb_eq_sum, sum_filter, sum_filter, sum_filter,
        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      have hP0 : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
      cases hFx : F x <;> cases hHx : H x
      · simp [signVal_false]
        nlinarith [hS_false x hFx]
      · simp [signVal_true]
        nlinarith [hS_nonneg x, mul_nonneg hδ_pos.le (pow_nonneg (zero_le_two (α := ℝ)) c)]
      · simp [signVal_false]
        nlinarith [hS_le x]
      · simp [signVal_true]
        nlinarith [hS_true x hFx]
    have hδ_pow : δ * (2 : ℝ) ^ c = α / 2 := by
      simp only [δ, pow_succ]
      field_simp
    have hβ0 : 0 ≤ β := jointProb_nonneg P F H true false
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ one_le_two
    have h1ab : α * δ + (1 - α - β) * (δ * (2 : ℝ) ^ c) ≤ δ * (2 : ℝ) ^ c := by
      have h1 : α * δ ≤ α * (δ * (2 : ℝ) ^ c) := by nlinarith [mul_nonneg hα.le hδ_pos.le]
      have h2 : 0 ≤ β * (δ * (2 : ℝ) ^ c) := by positivity
      linarith
    linarith
  -- Step 5: Equation (4.4): `⟨S, -H ∘ P⟩ ≤ 2^(c + c') * D` with `c' = 2 * r * M.commBits`.
  set c' : ℕ := 2 * r * M.commBits
  have h44 : ∑ x, S x * (-signVal (H x)) * (P x).toReal ≤ (2 : ℝ) ^ (c + c') * D := by
    have hbranch (w : BitString M.guessBits) :
        ∑ x, ew w x * (-signVal (H x)) * (P x).toReal ≤ (2 : ℝ) ^ c' * D := by
      have hswap : ∑ x, ew w x * (-signVal (H x)) * (P x).toReal =
          ∑' p : NOF.Protocol X Bool, (Fw w p).toReal *
            (∑ x, (if p.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal) := by
        have hmul (x : ∀ i, X i) :
            ew w x * (-signVal (H x)) * (P x).toReal =
              ∑' p : NOF.Protocol X Bool, (Fw w p).toReal *
                ((if p.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal) := by
          simp only [ew, mul_assoc, ← tsum_mul_right]
        simp_rw [hmul]
        rw [← Summable.tsum_finsetSum (f := fun x (p : NOF.Protocol X Bool) =>
          (Fw w p).toReal * ((if p.run x = true then (1 : ℝ) else 0) *
            (-signVal (H x)) * (P x).toReal)) (fun x _ =>
          summable_pmf_mul_of_bdd (Fw w) (B := (P x).toReal) fun p => by
            rw [abs_mul, abs_mul, abs_neg, abs_signVal, mul_one,
              abs_of_nonneg ENNReal.toReal_nonneg]
            split_ifs <;> simp [ENNReal.toReal_nonneg])]
        exact tsum_congr fun p => by rw [← Finset.mul_sum]
      rw [hswap]
      refine tsum_pmf_mul_le (Fw w) ⟨1, fun p => ?_⟩ fun p hp => ?_
      · calc |∑ x, (if p.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal|
            ≤ ∑ x, |(if p.run x = true then (1 : ℝ) else 0) * (-signVal (H x)) * (P x).toReal| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, (P x).toReal := sum_le_sum fun x _ => by
              rw [abs_mul, abs_mul, abs_neg, abs_signVal, mul_one,
                abs_of_nonneg ENNReal.toReal_nonneg]
              split_ifs <;> simp [ENNReal.toReal_nonneg]
          _ = 1 := Cslib.Probability.PMF.sum_toReal P
      · have hFw_depth : (Fw w).depth ≤ c' := by
          simpa [Fw, c'] using NOF.PublicCoin.depth_amplify_le (M.depth_le w) r
        have hp_depth : p.depth ≤ c' := by
          exact_mod_cast (NOF.PublicCoin.depth_le_depth hp).trans hFw_depth
        have hcorr := abs_sum_indicator_run_true_le p P H (fun _ _ => true)
        simp only [NOF.cylinderIntersection_true, Set.mem_univ, filter_true] at hcorr
        exact (le_abs_self _).trans <| hcorr.trans <|
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp_depth) NOF.discrepancy_nonneg
    have hswap_w : ∑ x, S x * (-signVal (H x)) * (P x).toReal =
        ∑ w : BitString M.guessBits, ∑ x, ew w x * (-signVal (H x)) * (P x).toReal := by
      simp only [S, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap_w]
    calc _ ≤ ∑ _w : BitString M.guessBits, (2 : ℝ) ^ c' * D := sum_le_sum fun w _ => hbranch w
      _ = (2 : ℝ) ^ M.guessBits * ((2 : ℝ) ^ c' * D) := by simp
      _ ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ c' * D) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (le_trans (Nat.le_add_right _ _) hcost))
            (mul_nonneg (by positivity) NOF.discrepancy_nonneg)
      _ = (2 : ℝ) ^ (c + c') * D := by rw [pow_add, mul_assoc]
  -- Step 6: Combine (4.3) and (4.4) to bound `Q` by a quadratic in `c`.
  have hcomb : α / 2 ≤ (2 : ℝ) ^ (c + c') * (β + D) := by
    have hpow : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (c + c') :=
      pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    have hβ0 : 0 ≤ β := jointProb_nonneg P F H true false
    nlinarith
  have hQ_le : Q ≤ (c : ℝ) + (c' : ℝ) + 1 := by
    have hdiv : α / (β + D) ≤ (2 : ℝ) ^ (c + c' + 1) := by
      rw [div_le_iff₀ hden, pow_succ]
      linarith
    calc Q = Real.logb 2 (α / (β + D)) := rfl
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (c + c' + 1)) :=
        Real.logb_le_logb_of_le one_lt_two (div_pos hα hden) hdiv
      _ = ((c + c' + 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ = (c : ℝ) + (c' : ℝ) + 1 := by push_cast; ring
  have hc'_le : (c' : ℝ) ≤ 12 * (c : ℝ) ^ 2 + 24 * (c : ℝ) * Real.logb 2 (2 / α) := by
    have hcomm : (M.commBits : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast (Nat.le_add_left M.commBits M.guessBits).trans hcost
    have hr_le : (r : ℝ) ≤ 6 * ((c : ℝ) + 2 * Real.logb 2 (2 / α)) := by
      have : (r : ℝ) = 6 * (k : ℝ) := by push_cast [r]; rfl
      linarith
    calc (c' : ℝ) = 2 * (r : ℝ) * (M.commBits : ℝ) := by push_cast [c']; ring
      _ ≤ 2 * (6 * ((c : ℝ) + 2 * Real.logb 2 (2 / α))) * (c : ℝ) := by
          have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith
      _ = 12 * (c : ℝ) ^ 2 + 24 * (c : ℝ) * Real.logb 2 (2 / α) := by ring
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hquad : Q ≤ 14 * (c : ℝ) ^ 2 + 24 * (c : ℝ) * Real.logb 2 (2 / α) := by
    nlinarith
  exact min_sqrt_div_le_of_quadratic (Nat.cast_nonneg c) hL_pos hquad

/-- Negating `H` preserves multiparty discrepancy: `disc_P(-H) = disc_P(H)`. -/
theorem discrepancy_not (P : PMF (∀ i, X i)) (H : (∀ i, X i) → Bool) :
    NOF.discrepancy P (fun x => !H x) = NOF.discrepancy P H := by
  unfold NOF.discrepancy
  congr 1
  funext φ
  have heq : ∑ x with x ∈ NOF.cylinderIntersection φ, (P x).toReal * signVal (!H x) =
      -(∑ x with x ∈ NOF.cylinderIntersection φ, (P x).toReal * signVal (H x)) := by
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun x _ => by simp [signVal_not]
  rw [heq, abs_neg]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
private theorem jointProb_not_not (P : PMF (∀ i, X i)) (F H : (∀ i, X i) → Bool)
    (bF bH : Bool) :
    jointProb P (fun x => !F x) (fun x => !H x) bF bH = jointProb P F H (!bF) (!bH) := by
  simp only [jointProb]
  congr 2
  ext x
  simp [Bool.not_eq_eq_eq_not]

/-- **Corollary 4.2 (nondeterministic part)** (`paper.md:330-347`):
with `α = P(F⁻¹(+1) ∩ H⁻¹(+1))` and `β = P(F⁻¹(+1) ∩ H⁻¹(-1))`,
`N(-F) ≥ log₂(α / (β + disc_P(H)))`. -/
theorem corollary_4_2_nondet (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i))
    (hα : 0 < jointProb P F H false false)
    (hden : 0 < jointProb P F H false true + NOF.discrepancy P H) {c : ℕ}
    (hc : coNondetComplexity F ≤ c) :
    Real.logb 2 (jointProb P F H false false /
        (jointProb P F H false true + NOF.discrepancy P H)) ≤ (c : ℝ) := by
  have h := theorem_4_1_nondet (fun x => !F x) (fun x => !H x) P
    (by simpa [jointProb_not_not] using hα)
    (by simpa [jointProb_not_not, discrepancy_not] using hden) hc
  simpa [jointProb_not_not, discrepancy_not] using h

/-- **Corollary 4.2 (Merlin–Arthur part)** (`paper.md:330-347`):
with `α = P(F⁻¹(+1) ∩ H⁻¹(+1))`, `β = P(F⁻¹(+1) ∩ H⁻¹(-1))`, and
`Q = log₂(α / (β + disc_P(H)))`,
`MA(-F) ≥ min (√Q / 7) (Q / (38 * log₂(2 / α)))`. -/
theorem corollary_4_2_ma (F H : (∀ i, X i) → Bool) (P : PMF (∀ i, X i))
    (hα : 0 < jointProb P F H false false)
    (hden : 0 < jointProb P F H false true + NOF.discrepancy P H) {c : ℕ}
    (hc : maComplexityStd (fun x => !F x) ≤ c) :
    let α := jointProb P F H false false
    let β := jointProb P F H false true
    let Q := Real.logb 2 (α / (β + NOF.discrepancy P H))
    min (Real.sqrt Q / 7) (Q / (38 * Real.logb 2 (2 / α))) ≤ (c : ℝ) := by
  have h := theorem_4_1_ma (fun x => !F x) (fun x => !H x) P
    (by simpa [jointProb_not_not] using hα)
    (by simpa [jointProb_not_not, discrepancy_not] using hden) hc
  simpa [jointProb_not_not, discrepancy_not] using h

end NewCriteria

end Papers.toc_v006a010
